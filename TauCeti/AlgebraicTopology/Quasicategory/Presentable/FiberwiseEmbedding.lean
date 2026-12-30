/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseCompact
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.CoCartesian
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactEmbedding
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.MonoidalFibers
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidalAlgebra

/-!
# The embedding of a fibration with accessible fibres into an accessible quasicategory

Let `p : X ⟶ S` be a coCartesian fibration with `κ`-accessible fibres over a small base. The
fibrewise compact objects of `X` form an essentially small full subcategory, and every object of `X`
is a `κ`-filtered colimit of fibrewise compact objects. So there is a fully faithful functor from
`X` to a `κ`-accessible quasicategory `E` with small colimits which sends fibrewise compact objects
to `κ`-compact objects and preserves the `κ`-filtered colimits of the fibres. In particular, this
applies to the total space `C^⊗` of a `κ`-presentably symmetric monoidal quasicategory.

## Main results

* `SSet.HasAccessibleFibers.essentiallySmall_isFiberwiseCompact`
* `SSet.HasAccessibleFibers.exists_embedding`
* `SSet.IsCardinalPresentablyMonoidal.exists_embedding`

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.4.2.18.
* J. Lurie, *Higher Algebra*, §3.2.3.
-/

public section

universe w

open CategoryTheory Limits Opposite Simplicial TauCeti SSet.SymmetricMonoidal

namespace SSet

namespace HasAccessibleFibers

variable {κ : Cardinal.{w}} {X S : SSet.{w + 1}} {p : X ⟶ S} [CoCartesianFibration p]
  [S.Quasicategory] [IsLocallySmall.{w} S]

/-- The total space of a coCartesian fibration with accessible fibres is locally small. -/
theorem isLocallySmall (hp : HasAccessibleFibers κ p) : IsLocallySmall.{w} X :=
  .of_coCartesianFibration p fun b ↦
    have := hp.isCardinalAccessible b
    IsCardinalAccessible.isLocallySmall (κ := κ)

/-- The fibrewise compact objects form an essentially small full subcategory. -/
theorem essentiallySmall_isFiberwiseCompact (hp : HasAccessibleFibers κ p) [X.Quasicategory]
    [Small.{w} (S _⦋0⦌)] :
    EssentiallySmall.{w}
      (X.fullEnhancedSubcategory (IsFiberwiseCompact κ p) : SSet).HomotopyCategory := by
  have := hp.isLocallySmall
  have h (s : S _⦋0⦌) : ∃ A : Set ((fiber p s : SSet) _⦋0⦌), Small.{w} A ∧
      (∀ y ∈ A, IsCardinalCompact y κ) ∧
      ∀ x, IsCardinalCompact x κ → ∃ y ∈ A, ∃ e : Edge x y, e.IsEquivalence := by
    have := hp.isCardinalAccessible s
    have := IsCardinalAccessible.essentiallySmall_compactObjects.{w} (fiber p s : SSet) κ
    obtain ⟨A, hA, h⟩ := exists_small_representatives.{w}
      ((fiber p s : SSet).compactObjects κ : SSet)
    refine ⟨Set.range fun y : A ↦ y.val.val, inferInstance, ?_, fun x hx ↦ ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact (mem_compactObjects_obj_zero_iff _).1 y.val.property
    · obtain ⟨y, hy, e, he⟩ := h ⟨x, (mem_compactObjects_obj_zero_iff _).2 hx⟩
      exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, e.map (Subcomplex.ι _), he.map _⟩
  choose A hA hA' h using h
  refine essentiallySmall_homotopyCategory_fullEnhancedSubcategory_of_retracts X
    (Set.range fun z : Σ s, A s ↦ z.2.val.val) ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, _, rfl, hA' _ _ z.2.property⟩
  · rintro _ ⟨s, x, rfl, hx⟩
    obtain ⟨y, hy, e, he⟩ := h s x hx
    obtain ⟨i⟩ := HomotopyCategory.nonempty_iso_mk_iff.2 ⟨e.map (fiber p s).ι, he.map _⟩
    exact ⟨_, ⟨⟨s, y, hy⟩, rfl⟩, ⟨i.retract⟩⟩

/-- **The embedding theorem for fibrations with accessible fibres.** The total space of a
coCartesian fibration with `κ`-accessible fibres over a small base embeds fully faithfully into a
`κ`-accessible quasicategory with small colimits. The embedding sends fibrewise compact objects to
`κ`-compact objects, and it preserves the `κ`-filtered colimits of the fibres. -/
theorem exists_embedding (hp : HasAccessibleFibers κ p) (hκ : κ.IsRegular) [X.Quasicategory]
    [Small.{w} (S _⦋0⦌)] [S.IsStrictSegal] :
    ∃ (E : QCat.{w + 1}) (G : X ⟶ E.obj), IsCardinalAccessible E.obj κ ∧
      HasColimitsOfSize.{w, w + 1} E.obj ∧
      (∀ x, IsFiberwiseCompact κ p x → IsCardinalCompact (G.app _ x) κ) ∧
      (∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b G)) ∧
      PreservesCardinalSmallColimits
        ((X.fullEnhancedSubcategory (IsFiberwiseCompact κ p)).ι ≫ G) κ ∧
      ∀ {K : SSet.{w + 1}} [Small.{w} (Σ n : ℕ, K _⦋n⦌)] {r : K ⟶ X} {a : (coslice r) _⦋0⦌},
        IsCompactColimit (IsFiberwiseCompact κ p) a → coslice.IsColimit (r ≫ G)
          ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ a) := by
  have := hp.isLocallySmall
  have := hp.essentiallySmall_isFiberwiseCompact
  obtain ⟨E, G, h₁, h₂, h₃, h₄, h₅, h₆⟩ := QCat.exists_compactEmbedding hκ
    (X := ⟨X, inferInstance⟩) (P := IsFiberwiseCompact κ p) hp.exists_isCompactColimit.{w, w + 1}
  exact ⟨E, G.hom, h₁, h₂, h₃, h₄, h₅, fun h ↦ h₆ h⟩

end HasAccessibleFibers

/-- **The embedding theorem for symmetric monoidal quasicategories.** The total space `C^⊗` of a
`κ`-presentably symmetric monoidal quasicategory, `κ > ℵ₀`, embeds fully faithfully into a
`κ`-accessible quasicategory with small colimits. The embedding sends families of `κ`-compact
objects to `κ`-compact objects, and it preserves the `κ`-filtered colimits of the fibres. -/
theorem IsCardinalPresentablyMonoidal.exists_embedding {κ : Cardinal.{w}} {X : SSet.{w + 1}}
    {q : X ⟶ nerve FinPointed.{w + 1}} [CoCartesianFibration q] [X.Quasicategory]
    (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q) (hκ' : Cardinal.aleph0 < κ) :
    ∃ (E : QCat.{w + 1}) (G : X ⟶ E.obj), IsCardinalAccessible E.obj κ ∧
      HasColimitsOfSize.{w, w + 1} E.obj ∧
      (∀ x, IsFiberwiseCompact κ q x → IsCardinalCompact (G.app _ x) κ) ∧
      (∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b G)) ∧
      PreservesCardinalSmallColimits
        ((X.fullEnhancedSubcategory (IsFiberwiseCompact κ q)).ι ≫ G) κ ∧
      ∀ {K : SSet.{w + 1}} [Small.{w} (Σ n : ℕ, K _⦋n⦌)] {r : K ⟶ X} {a : (coslice r) _⦋0⦌},
        IsCompactColimit (IsFiberwiseCompact κ q) a → coslice.IsColimit (r ≫ G)
          ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ a) := by
  have := hq.isCardinalAccessible
  have hκ :=
    IsCardinalAccessible.isRegular (C := (fiber q (FinPointed.mk 1).vertex : SSet)) (κ := κ)
  have : Small.{w} ((nerve FinPointed.{w + 1}) _⦋0⦌) :=
    small_of_injective (β := FinPointed.{w + 1}) nerveEquiv.injective
  exact (hq.hasAccessibleFibers hκ').exists_embedding hκ

end SSet
