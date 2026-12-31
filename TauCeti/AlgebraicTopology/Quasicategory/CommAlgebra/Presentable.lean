/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.SmallLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.Sifted
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Free
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.SiftedColimits
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Monad.ColimitExistence
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseCompact
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.MonoidalFibers
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible

/-!
# Presentability of the quasicategory of commutative algebras

Let `C^⊗` be a `κ`-presentably symmetric monoidal quasicategory for an uncountable regular cardinal
`κ`. We show that the quasicategory `CAlg(C)` of commutative algebras in `C` is `κ`-accessible and
has small colimits. The functor `CAlg(C) ⟶ C` to underlying objects is conservative and preserves
`κ`-filtered colimits and geometric realizations. The free commutative algebras on `κ`-compact
objects of `C` are `κ`-compact and generate the `κ`-compact objects of `CAlg(C)` under `κ`-small
colimits.

## Main results

* `SSet.IsCardinalPresentablyMonoidal.preservesCardinalFilteredColimits_forget`
* `SSet.IsCardinalPresentablyMonoidal.hasColimitsOfSize_algebraFunctors`: small colimits of
  commutative algebras.
* `SSet.IsCardinalPresentablyMonoidal.isCardinalAccessible_algebraFunctors`: `κ`-accessibility and
  the generation by free commutative algebras.

## References

* J. Lurie, *Higher Algebra*, Corollaries 3.2.3.3 and 3.2.3.5.
-/

public section

universe w v

open CategoryTheory Simplicial Opposite TauCeti

namespace SSet.IsCardinalPresentablyMonoidal

section

variable {X : SSet.{max (w + 1) v}} {q : X ⟶ nerve FinPointed.{max (w + 1) v}} {κ : Cardinal.{w}}
  {K : SSet.{max (w + 1) v}} [K.Quasicategory]
  [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]

/-- The colimits of filtered shapes which are quasicategories exist fibrewise. -/
private lemma hasFiberwiseColimits_of_quasicategory
    (hq : IsCardinalPresentablyMonoidal.{w, v} κ q) :
    IsWeaklyContractible K ∧ HasFiberwiseColimits K q := by
  have := hq.symmetricMonoidal
  have := hq.hasColimitsOfSize
  have := hq.isCardinalAccessible
  have hκ :=
    IsCardinalAccessible.isRegular (C := (fiber q (FinPointed.mk 1).vertex : SSet)) (κ := κ)
  have : IsWeaklyContractible K := IsCardinalFiltered.isWeaklyContractible hκ.aleph0_le
  have : IsSifted K := IsCardinalFiltered.isSifted hκ K
  have hK : PreservesTensorColimits (fun _ : PUnit.{1} ↦ K) q := fun a ↦ by
    obtain ⟨s, t, h₀, h₁, h₂, ht⟩ := hq.preservesTensorColimits a
    have := (preservesColimitsOfShapes_smallShape_iff t).1 ht
    exact ⟨s, t, h₀, h₁, h₂, (preservesColimitsOfShapes_iff_isColimit_map _ t).2
      fun _ _ _ h _ hc ↦
        PreservesColimitsOfSize.isColimit_map_of_small.{w, max (w + 1) v} t h hc⟩
  exact ⟨inferInstance, hK.hasFiberwiseColimits ((hasColimitsOfShapes_iff_exists_isColimit _).2
    fun _ p ↦ HasColimitsOfSize.exists_isColimit_of_small.{w, max (w + 1) v} p)⟩

/-- **Filtered colimits of commutative algebras exist**, for shapes which are quasicategories. The
ambient quasicategory may be large. -/
theorem exists_isColimitCocone_algebraFunctors (hq : IsCardinalPresentablyMonoidal.{w, v} κ q)
    (d : K ⟶ algebraFunctors q) :
    ∃ φ : join K Δ[0] ⟶ algebraFunctors q, join.inl _ _ ≫ φ = d ∧ IsColimitCocone φ := by
  have := hq.symmetricMonoidal
  obtain ⟨_, hK⟩ := hq.hasFiberwiseColimits_of_quasicategory (K := K)
  exact algebraFunctors.hasColimitsOfShapes_of_hasFiberwiseColimits
    (fun _ : PUnit.{1} ↦ hK) ⟨⟩ d

/-- **Filtered colimits of commutative algebras are computed on underlying objects**, for shapes
which are quasicategories. In contrast to
`SSet.IsCardinalPresentablyMonoidal.preservesCardinalFilteredColimits_forget`, the ambient
quasicategory may be large. -/
theorem isColimitCocone_comp_forget (hq : IsCardinalPresentablyMonoidal.{w, v} κ q)
    {φ : join K Δ[0] ⟶ algebraFunctors q} (hφ : IsColimitCocone φ) :
    IsColimitCocone (φ ≫ algebraFunctors.forget q) := by
  have := hq.symmetricMonoidal
  obtain ⟨_, hK⟩ := hq.hasFiberwiseColimits_of_quasicategory (K := K)
  exact algebraFunctors.preservesColimitsOfShapes_forget (fun _ : PUnit.{1} ↦ hK) ⟨⟩ _ hφ

end

variable {X : SSet.{w + 1}} {q : X ⟶ nerve FinPointed.{w + 1}} {κ : Cardinal.{w}}
  [CoCartesianFibration q]

/-- The fibres have `κ`-filtered colimits, which are colimits in the total space. -/
private lemma hasFiberwiseColimits (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q)
    (hκ' : Cardinal.aleph0 < κ) (K : SSet.{w + 1}) [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [K.IsCardinalFiltered κ] : HasFiberwiseColimits K q := by
  have h := hq.hasAccessibleFibers hκ'
  refine hasFiberwiseColimits_iff.2 fun s d hd ↦ ?_
  have := h.isCardinalAccessible s
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := (fiber q s : SSet)) (κ := κ)
  obtain ⟨φ, hφ, hφ'⟩ := (exists_isColimitCocone_iff (fiber.lift d q s hd)).2
    (HasCardinalFilteredColimits.exists_isColimit (κ := κ) _)
  exact ⟨φ ≫ (fiber q s).ι, by rw [reassoc_of% hφ, fiber.lift_ι],
    h.isColimitCocone_of_isCardinalFiltered.{w, w + 1} hφ',
    by rw [Category.assoc, fiber.ι_comp, comp_const]⟩

/-- **Filtered colimits of commutative algebras are computed on underlying objects.** -/
theorem preservesCardinalFilteredColimits_forget
    (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q) (hκ' : Cardinal.aleph0 < κ) :
    PreservesCardinalFilteredColimits (algebraFunctors.forget q) κ where
  isColimit_map K _ _ p r h c hc := by
    have := hq.symmetricMonoidal
    have : IsWeaklyContractible K := IsCardinalFiltered.isWeaklyContractible hκ'.le
    exact (isColimitCocone_comp_iff c _ h).1 (algebraFunctors.preservesColimitsOfShapes_forget
      (fun _ : PUnit.{1} ↦ hq.hasFiberwiseColimits hκ' K) ⟨⟩ _ ((isColimitCocone_iff c).2 hc))

/-- **Small colimits of commutative algebras** exist in a presentably symmetric monoidal
quasicategory. -/
theorem hasColimitsOfSize_algebraFunctors (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q)
    (hκ' : Cardinal.aleph0 < κ) : HasColimitsOfSize.{w, w + 1} (algebraFunctors q : SSet) := by
  have := hq.symmetricMonoidal
  have := hq.hasColimitsOfSize
  obtain ⟨F, ⟨adj⟩⟩ := hq.exists_adjunction_forget hκ'
  have hr := fun _ : PUnit.{1} ↦
    hq.preservesTensorColimits.hasFiberwiseRealizations_of_small.{w, w + 1}
  exact hasColimitsOfShapes_smallShape_iff.1 (adj.hasColimitsOfShapes_of_isBarrBeck
    (fun _ _ ↦ algebraFunctors.isEquivalence_of_map_forget q)
    (algebraFunctors.hasColimitsOfShapes_of_hasFiberwiseColimits hr)
    (algebraFunctors.preservesColimitsOfShapes_forget hr)
    (hasColimitsOfShapes_smallShape_iff.{w, w + 1}.2 hq.hasColimitsOfSize))

/-- **Accessibility of the quasicategory of commutative algebras.** The commutative algebras in a
`κ`-presentably symmetric monoidal quasicategory form a `κ`-accessible quasicategory. The free
commutative algebras on `κ`-compact objects are `κ`-compact, and generate the `κ`-compact
commutative algebras under `κ`-small colimits. -/
theorem isCardinalAccessible_algebraFunctors (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q)
    (hκ' : Cardinal.aleph0 < κ) :
    IsCardinalAccessible (algebraFunctors q : SSet) κ ∧
    ∃ F : (⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ : QCat.{w + 1}) ⟶
        ⟨algebraFunctors q, inferInstance⟩,
      Nonempty (Bicategory.Adjunction F (ObjectProperty.homMk (algebraFunctors.forget q))) ∧
      (∀ c, IsCardinalCompact c κ → IsCardinalCompact (F.hom.app _ c) κ) ∧
      ∀ Q : (algebraFunctors q) _⦋0⦌ → Prop, (∀ c, IsCardinalCompact c κ → Q (F.hom.app _ c)) →
        (∀ x y, Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) → Q y → Q x) →
        (∀ ⦃K : SSet.{w + 1}⦄, HasCardinalLT K.N κ → ∀ (p : K ⟶ algebraFunctors q)
          (c : (coslice p) _⦋0⦌), (∀ k, Q (p.app _ k)) → coslice.IsColimit p c →
            Q ((coslice.π p).app _ c)) →
        ∀ x, IsCardinalCompact x κ → Q x := by
  have := hq.symmetricMonoidal
  have := hq.isCardinalAccessible
  have hκ :=
    IsCardinalAccessible.isRegular (C := (fiber q (FinPointed.mk 1).vertex : SSet)) (κ := κ)
  have : IsLocallySmall.{w} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    IsCardinalAccessible.isLocallySmall κ
  have := algebraFunctors.isLocallySmall.{w, w + 1} q
  have := hq.hasColimitsOfSize_algebraFunctors hκ'
  obtain ⟨F, ⟨adj⟩⟩ := hq.exists_adjunction_forget hκ'
  let G : (⟨algebraFunctors q, inferInstance⟩ : QCat.{w + 1}) ⟶
    ⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩ :=
      ObjectProperty.homMk (algebraFunctors.forget q)
  have : PreservesCardinalFilteredColimits G.hom κ :=
    hq.preservesCardinalFilteredColimits_forget hκ'
  have adj' : Bicategory.Adjunction F G := adj
  obtain ⟨h₁, h₂, h₃⟩ := adj'.isCardinalAccessible_of_isEquivalence_of_map.{w, w + 1} hκ hκ'
    (fun _ _ ↦ algebraFunctors.isEquivalence_of_map_forget q)
  exact ⟨h₁, F, ⟨adj⟩, h₂, h₃⟩

end SSet.IsCardinalPresentablyMonoidal
