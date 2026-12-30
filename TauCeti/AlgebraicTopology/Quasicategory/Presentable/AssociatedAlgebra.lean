/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactProducts
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableDuality
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Initial
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PreservingMorphisms
import TauCeti.AlgebraicTopology.SimplicialNerve.SubcategorySimplices

/-!
# Associated algebras in the category of presentable quasicategories

Let `M` be a homotopy commutative monoid whose underlying quasicategory is `κ`-presentable and
whose operations preserve colimits in each variable and send tuples of `κ`-compact objects to
`κ`-compact objects. A commutative algebra associated with `M` in the category of multilinear
functors factors through the wide subcategory of the functors that preserve `κ`-compact objects.

## Main results

* `SSet.MultilinearDiagram.Represents.preserving`
* `SSet.MultilinearDiagram.IsMultilinear.IsAssociated.exists_comp_ι_eq`
* `SSet.IsMultilinearMonoid.IsAssociatedAlgebra.exists_comp_ι_eq`

## References

* J. Lurie, *Higher Algebra*, Lemma 5.3.2.12.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace SSet

open QCat MultilinearOperators HomotopyCategory PresentableTensor

variable {κ : Cardinal.{w}}

namespace PresentableTensor

/-- An edge which is equivalent to a functor that preserves `κ`-compact objects is given by such
a functor. -/
theorem exists_preserving_of_homMk_comp_eq
    {X Y : MultilinearOperators smallShape.{w, u} (objects.{w, u} κ)}
    {x y : (SimplicialNerve (MultilinearOperators smallShape.{w, u} (objects.{w, u} κ))) _⦋0⦌}
    {a : Edge ((vertexEquiv _).symm X) x} (ha : a.IsEquivalence)
    {b : Edge ((vertexEquiv _).symm Y) y} (hb : b.IsEquivalence)
    {f : X ⟶ Y} (hf : (compactRestriction.{w, u} κ).preserving f) {d : Edge x y}
    (h : homMk a ≫ homMk d = homMk (edgeMk f) ≫ homMk b) :
    ∃ (X' Y' : MultilinearOperators smallShape.{w, u} (objects.{w, u} κ)) (g : X' ⟶ Y'),
      (compactRestriction.{w, u} κ).preserving g ∧ (edgeMk g).edge = d.edge := by
  obtain ⟨X', rfl⟩ := (vertexEquiv _).symm.surjective x
  obtain ⟨Y', rfl⟩ := (vertexEquiv _).symm.surjective y
  obtain ⟨a, rfl⟩ := edgeMk_surjective a
  obtain ⟨b, rfl⟩ := edgeMk_surjective b
  obtain ⟨d, rfl⟩ := edgeMk_surjective d
  exact ⟨X', Y', d, preserving_of_homMk_comp_eq ha hb hf h, rfl⟩

end PresentableTensor

namespace MultilinearDiagram

attribute [local instance] uliftCategory

variable {L : Type (max w u)} [SmallCategory L] {M : MultilinearDiagram L}

/-- The maps of a diagram of quasicategories, which are thought of as products, send tuples of
`κ`-compact objects to tuples of `κ`-compact objects. -/
@[expose]
def PreservesCompactTuples (κ : Cardinal.{w}) (M : MultilinearDiagram L) : Prop :=
  ∀ ⦃l l' : L⦄ (β : l ⟶ l') (x : (M.functor.obj l) _⦋0⦌),
    (∀ i, IsCardinalCompact ((M.proj l i).app _ x) κ) →
      ∀ j, IsCardinalCompact ((M.functor.map β ≫ M.proj l' j).app _ x) κ

variable [∀ l, Quasicategory (M.functor.obj l)]

/-- The morphisms that represent the maps of `M` send tuples of `κ`-compact objects to `κ`-compact
objects. -/
theorem Represents.preserving [hq : ∀ l i, Quasicategory (M.factor l i)]
    (hS : ∀ l, IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩) (ObjectProperty.homMk (piObj.lift (M.proj l))))
    (hA : ∀ l i, objects.{w, u} κ (M.factor l i)) (hM : M.PreservesCompactTuples κ)
    {m n : L} {β : m ⟶ n} {g : sequence smallShape.{w, u} M hA m ⟶
      sequence smallShape.{w, u} M hA n} (hg : Represents hA β g) :
    (compactRestriction.{w, u} κ).preserving g := by
  classical
  obtain ⟨g, g'⟩ := g
  obtain ⟨rfl, hg⟩ := hg
  have hA' (i) : IsCardinalAccessible (M.factor m i) κ := (hA m i).choose_spec.1
  have hA'' (i) : HasColimitsOfSize.{w, u} (M.factor m i) := (hA m i).choose_spec.2
  choose a ha using fun i ↦ HasColimitsOfSize.exists_isInitialVertex.{w, u} (C := M.factor m i)
  have ha' (i) : IsCardinalCompact (a i) κ :=
    have := IsCardinalAccessible.hasCardinalFilteredColimits (C := M.factor m i) (κ := κ)
    (ha i).isCardinalCompact (IsCardinalAccessible.isRegular (M.factor m i)).aleph0_le
  refine (preserving_iff_forall_isCardinalCompact _).2 fun j y hy ↦ ?_
  let z : (piObj (M.factor m)) _⦋0⦌ := fun i ↦
    if h : (M.index.map β).toFun i.succ = j.succ then y ⟨i, h⟩ else a i
  have hz i : IsCardinalCompact (z i) κ := by
    by_cases h : (M.index.map β).toFun i.succ = j.succ
    · exact cast (congrArg (IsCardinalCompact · κ) (dite_eq_left h).symm) (hy ⟨i, h⟩)
    · exact cast (congrArg (IsCardinalCompact · κ) (dite_eq_right h).symm) (ha' i)
  have : (mapHomotopyCategory (piObj.lift (M.proj m))).IsEquivalence :=
    (hS m).isEquivalence_mapHomotopyCategory
  obtain ⟨x, e, he⟩ := (essSurj_mapHomotopyCategory_iff (piObj.lift (M.proj m))).1 inferInstance z
  have hx i : IsCardinalCompact ((M.proj m i).app _ x) κ :=
    (he.map (piObj.proj _ i)).isCardinalCompact_iff.2 (hz i)
  let r : piObj (M.factor m) ⟶
      piObj fun i : FinPointed.Hom.Over (M.index.map β) j ↦ M.factor m i.val :=
    piObj.lift fun i ↦ piObj.proj _ i.val
  have hr : r.app _ z = y := funext fun i ↦ dite_eq_left i.property
  have : ((sequence smallShape.{w, u} M hA n).fam j).Quasicategory := hq n j
  have h₁ := (he.map (r ≫ MultilinearOperators.functor (X := sequence smallShape.{w, u} M hA m)
    (Y := sequence smallShape.{w, u} M hA n) ⟨M.index.map β, g'⟩ j)).isCardinalCompact_iff
      (κ := κ)
  have h₂ := hM β x hx j
  obtain ⟨c⟩ := EquivalentFunctors.nonempty_iso_app
    (Y := (sequence smallShape.{w, u} M hA n).fam j) (hg j) x
  obtain ⟨c, hc⟩ := nonempty_iso_mk_iff.1 ⟨c⟩
  have h₃ := h₁.1 (hc.isCardinalCompact_iff.2 h₂)
  rw [← hr]
  exact h₃

/-- **Associated functors preserve compact objects.** If the maps of a diagram send tuples of
`κ`-compact objects to `κ`-compact objects, then every associated functor factors through the wide
subcategory of the functors of several variables that preserve `κ`-compact objects. -/
theorem IsMultilinear.IsAssociated.exists_comp_ι_eq [∀ l i, Quasicategory (M.factor l i)]
    (hS : ∀ l, IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩) (ObjectProperty.homMk (piObj.lift (M.proj l))))
    {hA : ∀ l i, objects.{w, u} κ (M.factor l i)} (hM : M.PreservesCompactTuples κ)
    {hM' : M.IsMultilinear smallShape.{w, u}} {I : Type (max w u + 1)} [SmallCategory I]
    {E : I ⥤ ULift.{max w u + 1} L}
    {s : nerve I ⟶ SimplicialNerve (MultilinearOperators smallShape.{w, u} (objects.{w, u} κ))}
    (hs : hM'.IsAssociated hA E s) :
    ∃ b : nerve I ⟶ PresentableTensor.{w, u} κ, b ≫ PresentableTensor.ι κ = s := by
  have h₀ (l i) : ∃ a, (M.factor l i).IsInitialVertex a :=
    have : HasColimitsOfSize.{w, u} (M.factor l i) := (hA l i).choose_spec.2
    HasColimitsOfSize.exists_isInitialVertex.{w, u}
  obtain ⟨e, he, h⟩ := hs.exists_edges h₀ hS
  refine exists_comp_simplicialNerveMap_simplicialInclusion_eq
    (fun _ _ _ _ ↦ preserving_of_edge) _ fun d ↦ ?_
  obtain ⟨m, n, β, rfl⟩ : ∃ (m n : I) (β : m ⟶ n), (nerve.edgeMk β).edge = d :=
    ⟨_, _, _, ComposableArrows.mk₁_hom d⟩
  obtain ⟨g, hg⟩ := hM'.exists_represents hA (l := (E.obj m).down) (l' := (E.obj n).down) (E.map β)
  exact exists_preserving_of_homMk_comp_eq (he m) (he n) (Represents.preserving hS hA hM hg)
    (h β g hg)

end MultilinearDiagram

namespace IsMultilinearMonoid

attribute [local instance] uliftCategory

variable {M : FinPointed.{max w u} ⥤ SSet.{max w u}} [∀ n, Quasicategory (M.obj n)]

/-- **The associated algebra preserves compact objects.** A commutative algebra associated with
`M` factors through the wide subcategory of the functors of several variables that preserve
`κ`-compact objects. -/
theorem IsAssociatedAlgebra.exists_comp_ι_eq (hS : IsSegalDiagram M)
    {hA : objects.{w, u} κ (M.obj (.mk 1))} (hM : PreservesCompactProducts κ M)
    {hM' : IsMultilinearMonoid smallShape.{w, u} M} {R : (InfinityOperad.commAlgebras
      (projection (toFinPointed smallShape.{w, u} (objects.{w, u} κ))) : SSet) _⦋0⦌}
    (hR : hM'.IsAssociatedAlgebra hA R) :
    ∃ b : nerve FinPointed.{max w u + 1} ⟶ PresentableTensor.{w, u} κ,
      b ≫ PresentableTensor.ι κ = (ihomOver.obj₀Equiv R.val).val :=
  MultilinearDiagram.IsMultilinear.IsAssociated.exists_comp_ι_eq (M := monoidDiagram M) hS
    (fun _ _ β x hx j ↦ (congrArg (fun k ↦ IsCardinalCompact (k.app (op ⦋0⦌) x) κ)
      (M.map_comp β (FinPointed.ρ j))).mp (hM _ x hx)) hR

end IsMultilinearMonoid

end SSet

end
