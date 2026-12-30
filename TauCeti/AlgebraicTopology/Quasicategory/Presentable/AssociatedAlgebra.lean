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

* `SSet.IsMultilinearMonoid.Represents.preserving`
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

namespace IsMultilinearMonoid

attribute [local instance] uliftCategory

variable {M : FinPointed.{max w u} ⥤ SSet.{max w u}} [∀ n, Quasicategory (M.obj n)]

/-- The morphisms that represent the operations of `M` send tuples of `κ`-compact objects to
`κ`-compact objects. -/
theorem Represents.preserving (hS : IsSegalDiagram M)
    (hA : objects.{w, u} κ (M.obj (.mk 1))) (hM : PreservesCompactProducts κ M)
    {m n : FinPointed.{max w u}} {β : m ⟶ n} {g : constantSequence smallShape.{w, u} M hA m ⟶
      constantSequence smallShape.{w, u} M hA n} (hg : Represents hA β g) :
    (compactRestriction.{w, u} κ).preserving g := by
  classical
  obtain ⟨g, g'⟩ := g
  obtain ⟨rfl, hg⟩ := hg
  have : IsCardinalAccessible (M.obj (.mk 1)) κ := hA.choose_spec.1
  have : HasColimitsOfSize.{w, u} (M.obj (.mk 1)) := hA.choose_spec.2
  obtain ⟨a, ha⟩ : ∃ a, (M.obj (.mk 1)).IsInitialVertex a :=
    HasColimitsOfSize.exists_isInitialVertex.{w, u}
  have ha' : IsCardinalCompact a κ :=
    have := IsCardinalAccessible.hasCardinalFilteredColimits (C := M.obj (.mk 1)) (κ := κ)
    ha.isCardinalCompact (IsCardinalAccessible.isRegular (M.obj (.mk 1))).aleph0_le
  refine (preserving_iff_forall_isCardinalCompact _).2 fun j y hy ↦ ?_
  let z : (piObj fun _ : Fin m.len ↦ M.obj (.mk 1)) _⦋0⦌ := fun i ↦
    if h : g.toFun i.succ = j.succ then y ⟨i, h⟩ else a
  have hz i : IsCardinalCompact (z i) κ := by
    by_cases h : g.toFun i.succ = j.succ
    · exact cast (congrArg (IsCardinalCompact · κ) (dite_eq_left h).symm) (hy ⟨i, h⟩)
    · exact cast (congrArg (IsCardinalCompact · κ) (dite_eq_right h).symm) ha'
  have : (mapHomotopyCategory (piObj.lift fun i ↦ M.map (FinPointed.ρ (n := m) i))).IsEquivalence :=
    (hS m).isEquivalence_mapHomotopyCategory
  obtain ⟨x, e, he⟩ := (essSurj_mapHomotopyCategory_iff
    (piObj.lift fun i ↦ M.map (FinPointed.ρ (n := m) i))).1 inferInstance z
  have hx i : IsCardinalCompact ((M.map (FinPointed.ρ i)).app _ x) κ :=
    (he.map (piObj.proj _ i)).isCardinalCompact_iff.2 (hz i)
  let r : (piObj fun _ : Fin m.len ↦ M.obj (.mk 1)) ⟶
      piObj fun _ : FinPointed.Hom.Over g j ↦ M.obj (.mk 1) := piObj.lift fun i ↦ piObj.proj _ i.val
  have hr : r.app _ z = y := funext fun i ↦ dite_eq_left i.property
  have : ((constantSequence smallShape.{w, u} M hA n).fam j).Quasicategory :=
    inferInstanceAs (M.obj (.mk 1)).Quasicategory
  have h₁ := (he.map (r ≫ functor (X := constantSequence smallShape.{w, u} M hA m)
    (Y := constantSequence smallShape.{w, u} M hA n) ⟨g, g'⟩ j)).isCardinalCompact_iff (κ := κ)
  have h₂ := hM (g ≫ FinPointed.ρ j) x hx
  rw [M.map_comp] at h₂
  obtain ⟨c⟩ := EquivalentFunctors.nonempty_iso_app
    (Y := (constantSequence smallShape.{w, u} M hA n).fam j) (hg j) x
  obtain ⟨c, hc⟩ := nonempty_iso_mk_iff.1 ⟨c⟩
  have h₃ := h₁.1 (hc.isCardinalCompact_iff.2 h₂)
  rw [← hr]
  exact h₃

/-- **The associated algebra preserves compact objects.** A commutative algebra associated with
`M` factors through the wide subcategory of the functors of several variables that preserve
`κ`-compact objects. -/
theorem IsAssociatedAlgebra.exists_comp_ι_eq (hS : IsSegalDiagram M)
    {hA : objects.{w, u} κ (M.obj (.mk 1))} (hM : PreservesCompactProducts κ M)
    {hM' : IsMultilinearMonoid smallShape.{w, u} M} {R : (InfinityOperad.commAlgebras
      (projection (toFinPointed smallShape.{w, u} (objects.{w, u} κ))) : SSet) _⦋0⦌}
    (hR : hM'.IsAssociatedAlgebra hA R) :
    ∃ b : nerve FinPointed.{max w u + 1} ⟶ PresentableTensor.{w, u} κ,
      b ≫ PresentableTensor.ι κ = (ihomOver.obj₀Equiv R.val).val := by
  have : HasColimitsOfSize.{w, u} (M.obj (.mk 1)) := hA.choose_spec.2
  obtain ⟨a, ha⟩ := HasColimitsOfSize.exists_isInitialVertex.{w, u} (C := M.obj (.mk 1))
  obtain ⟨e, he, h⟩ := MultilinearDiagram.IsMultilinear.IsAssociated.exists_edges
    (M := monoidDiagram M) (hM := hM') (fun _ _ ↦ ⟨a, ha⟩) hS hR
  refine exists_comp_simplicialNerveMap_simplicialInclusion_eq
    (fun _ _ _ _ ↦ preserving_of_edge) _ fun d ↦ ?_
  obtain ⟨m, n, β, rfl⟩ : ∃ (m n : FinPointed.{max w u + 1}) (β : m ⟶ n),
      (nerve.edgeMk β).edge = d := ⟨_, _, _, ComposableArrows.mk₁_hom d⟩
  obtain ⟨g, hg⟩ := MultilinearDiagram.IsMultilinear.exists_represents (M := monoidDiagram M)
    (hM := hM') (fun _ _ ↦ hA) (lowerFinPointed.map β)
  exact exists_preserving_of_homMk_comp_eq (he m) (he n) 
    (Represents.preserving hS hA hM hg) (h β g hg)

end IsMultilinearMonoid

end SSet

end
