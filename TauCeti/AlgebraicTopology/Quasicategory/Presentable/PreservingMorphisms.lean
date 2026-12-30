/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableOperators
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.InertComponents
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.InertLift
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension
import TauCeti.AlgebraicTopology.SimplicialNerve.HomotopicMorphisms
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.VertexValue

/-!
# Functors of several variables which preserve compact objects

The morphisms of `MultilinearOperators` between sequences of `κ`-presentable quasicategories whose
components send tuples of `κ`-compact objects to `κ`-compact objects form a wide subcategory
`(SSet.PresentableTensor.compactRestriction κ).preserving`. We show that this property is invariant
under homotopies, and under composition with equivalences in the simplicial nerve.

## Main results

* `SSet.PresentableTensor.preserving_iff_forall_isCardinalCompact`
* `SSet.PresentableTensor.preserving_of_isEquivalence`
* `SSet.PresentableTensor.preserving_of_homMk_comp_eq`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.7.10.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace SSet.PresentableTensor

open QCat MultilinearOperators HomotopyCategory

variable {κ : Cardinal.{w}}
  {X Y : MultilinearOperators smallShape.{w, u} (objects.{w, u} κ)}

/-- A morphism of sequences belongs to the wide subcategory if its components send tuples of
`κ`-compact objects to `κ`-compact objects. -/
theorem preserving_iff_forall_isCardinalCompact (f : X ⟶ Y) :
    (compactRestriction.{w, u} κ).preserving f ↔
      ∀ (l) (y : (piObj fun i : FinPointed.Hom.Over f.1 l ↦ X.fam i.val) _⦋0⦌),
        (∀ i, IsCardinalCompact (y i) κ) → IsCardinalCompact ((functor f l).app _ y) κ := by
  have h (l) (y : (piObj fun i : FinPointed.Hom.Over f.1 l ↦ X.fam i.val) _⦋0⦌) :
      (functor f l).app _ y = (show Functor.HomObj _ _ _ from (f.2 l).val).app _ (𝟙 _) y := by
    obtain ⟨g, hg⟩ := (ihomObj₀Equiv _ _).symm.surjective (f.2 l).val
    rw [functor, ← hg, Equiv.apply_symm_apply]
    exact (ihomObj₀Equiv_symm_app g (𝟙 _) y).symm
  rw [OperatorRestriction.preserving_iff]
  refine forall_congr' fun l ↦ ⟨fun H y hy ↦ ?_, fun H c a y ↦ ?_⟩
  · have := H _ (𝟙 _) fun i ↦ ⟨y i, (mem_compactObjects_obj_zero_iff _).2 (hy i)⟩
    rw [h]
    exact (mem_compactObjects_obj_zero_iff _).1 this
  · refine ((compactRestriction.{w, u} κ).mem_iff _).2 fun v ↦ ?_
    have hy := H ((piObj fun i : FinPointed.Hom.Over f.1 l ↦ X.fam i.val).map v.op
      (fun i ↦ (y i).val)) fun i ↦
        (mem_compactObjects_obj_zero_iff _).1
          (((X.fam i.val).compactObjects κ).map v.op (y i).property)
    rw [h] at hy
    refine Set.mem_of_eq_of_mem ?_ ((mem_compactObjects_obj_zero_iff _).2 hy)
    have ha : a ≫ v.op = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    refine (ConcreteCategory.congr_hom ((show Functor.HomObj _ _ _ from (f.2 l).val).naturality
      v.op a) _).symm.trans ?_
    exact congrArg (fun b ↦ (show Functor.HomObj _ _ _ from (f.2 l).val).app _ b _) ha

/-- The property to preserve `κ`-compact objects is invariant under homotopies. -/
theorem preserving_of_edge {f g : X ⟶ Y} (e : Edge (homEquiv' X Y f) (homEquiv' X Y g))
    (hf : (compactRestriction.{w, u} κ).preserving f) :
    (compactRestriction.{w, u} κ).preserving g := by
  replace e := e.ofEq (homEquiv'_apply f) (homEquiv'_apply g)
  obtain ⟨α, f⟩ := f
  obtain ⟨β, g⟩ := g
  obtain rfl : α = β :=
    (congrArg Sigma.fst e.src_eq).symm.trans (congrArg Sigma.fst e.tgt_eq)
  refine (preserving_iff_forall_isCardinalCompact _).2 fun l y hy ↦ ?_
  replace hf := (preserving_iff_forall_isCardinalCompact _).1 hf
  have : (Y.fam l).Quasicategory := IsColimitClass.quasicategory smallShape.{w, u} (Y.prop l)
  obtain ⟨a⟩ := (equivalentFunctors_of_edge e l).nonempty_iso_app y
  obtain ⟨a, ha⟩ := nonempty_iso_mk_iff.1 ⟨a⟩
  exact ha.isCardinalCompact_iff.1 (hf l y hy)

/-- Equivalences preserve `κ`-compact objects. -/
theorem preserving_of_isEquivalence {f : X ⟶ Y} (hf : (edgeMk f).IsEquivalence) :
    (compactRestriction.{w, u} κ).preserving f := by
  let q := projection (toFinPointed smallShape.{w, u} (objects.{w, u} κ))
  have hi : f.1.IsInert := by
    have h := (Edge.isEquivalence_iff_of_edge_eq
      ((Edge.map_edge _ _).trans (projection_app_edgeMk_edge _ f))).1 (hf.map q)
    have := (nerve.isEquivalence_edgeMk_iff _).1 h
    exact (FinPointed.Hom.isInert_iff _).2
      ((FinPointed.Hom.isInert_iff ((toFinPointed _ _).map f)).1
      ((FinPointed.inert_iff ((toFinPointed _ _).map f)).1 (FinPointed.inert_of_isIso _)))
  rw [preserving_iff_forall_isCardinalCompact]
  intro l y hy
  have := subsingleton_over_of_isInert hi l
  let i := (nonempty_over_of_isInert hi l).some
  have h := isCategoricalEquivalence_unaryPart_of_isCoCartesian hi (hf.isCoCartesian q) l i
  rw [← proj_unaryPart f l i]
  exact (h.isCardinalCompact_iff _ κ).2 (hy i)

/-- The property to preserve `κ`-compact objects is invariant under equivalences of source and
target. -/
theorem preserving_of_homMk_comp_eq {X' Y' : MultilinearOperators smallShape.{w, u}
    (objects.{w, u} κ)} {a : X ⟶ X'} (ha : (edgeMk a).IsEquivalence) {b : Y ⟶ Y'}
    (hb : (edgeMk b).IsEquivalence) {f : X ⟶ Y} (hf : (compactRestriction.{w, u} κ).preserving f)
    {g : X' ⟶ Y'} (h : homMk (edgeMk a) ≫ homMk (edgeMk g) = homMk (edgeMk f) ≫ homMk (edgeMk b)) :
    (compactRestriction.{w, u} κ).preserving g := by
  have ha' := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ha
  obtain ⟨c, hc⟩ := homMk_surjective (inv (homMk (edgeMk a)))
  have hc' : c.IsEquivalence := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 (by
    rw [hc]
    infer_instance)
  obtain ⟨c, rfl⟩ := edgeMk_surjective c
  have h₁ : homMk (edgeMk (c ≫ f ≫ b)) = homMk (edgeMk g) := by
    rw [← homMk_edgeMk_comp, ← homMk_edgeMk_comp, hc, IsIso.inv_comp_eq, h]
  obtain ⟨e⟩ := homMk_edgeMk_eq_iff.1 h₁
  exact preserving_of_edge e ((compactRestriction.{w, u} κ).preserving.comp_mem _ _
    (preserving_of_isEquivalence hc') ((compactRestriction.{w, u} κ).preserving.comp_mem _ _ hf
      (preserving_of_isEquivalence hb)))

end SSet.PresentableTensor

end
