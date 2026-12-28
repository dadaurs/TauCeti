/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Object
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Enriched
public import TauCeti.CategoryTheory.Enriched.OfMono
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Exchange

/-!
# The internal hom of quasicategories with `κ`-small colimits

Let `κ` be a regular cardinal and `A` an essentially small quasicategory with `κ`-small colimits.
The functors `A ⟶ Y` that preserve `κ`-small colimits form a quasicategory `rexFunctors κ A Y` with
the same properties. We construct the simplicial functor `Y ↦ rexFunctors κ A Y`.

## Main definitions

* `SSet.rexIhom hκ hA`: the simplicial functor `rexFunctors κ A -`.

## Main results

* `SSet.rexIhom_map_rexι`: on mapping spaces it is a restriction of the simplicial functor
  `Fun(A, -)`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w

open CategoryTheory SimplicialCategory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

open CatInftyΔ QCat

variable {κ : Cardinal.{w}}

/-- The object `rexFunctors κ A Y` of `RexSimplicial κ`. -/
noncomputable abbrev rexIhomObj (hκ : κ.IsRegular) {A Y : QCat.{w + 1}} (hA : IsRexObject κ A)
    (hY : IsRexObject κ Y) : RexSimplicial.{w, w + 1} κ :=
  rexMk ⟨rexFunctors κ A.obj Y.obj, inferInstance⟩ (hA.rexFunctors hκ hY)

variable (hκ : κ.IsRegular) {A X Y : QCat.{w + 1}} (hA : IsRexObject κ A)
  (hX : IsRexObject κ X) (hY : IsRexObject κ Y)

private lemma exists_rexIhomMap : ∃ φ : sHom (rexMk X hX) (rexMk Y hY) ⟶
    sHom (rexIhomObj hκ hA hX) (rexIhomObj hκ hA hY),
      φ ≫ rexι (hA.rexFunctors hκ hX) (hA.rexFunctors hκ hY) ≫
        (ihom _).map (rexFunctors κ A.obj Y.obj).ι =
          rexι hX hY ≫ curry (MonoidalClosed.comp A.obj X.obj Y.obj) ≫
            (pre (rexFunctors κ A.obj X.obj).ι).app _ := by
  have := hX.hasCardinalSmallColimits
  have := hY.hasCardinalSmallColimits
  let F := rexι hX hY ≫ curry (MonoidalClosed.comp A.obj X.obj Y.obj) ≫
    (pre (rexFunctors κ A.obj X.obj).ι).app _
  -- The functor given by a vertex is postcomposition.
  have hF (x) : ihomObj₀Equiv _ _ (F.app _ x) = (rexFunctors κ A.obj X.obj).ι ≫
      (ihom A.obj).map (ihomObj₀Equiv _ _ ((rexι hX hY).app _ x)) := by
    obtain ⟨g, hg⟩ := (ihomObj₀Equiv _ _).symm.surjective ((rexι hX hY).app _ x)
    have h₁ : (curry (MonoidalClosed.comp A.obj X.obj Y.obj)).app _ ((rexι hX hY).app _ x) =
        (ihomObj₀Equiv _ _).symm ((ihom A.obj).map g) := by
      rw [← hg]
      exact curry_comp_app_ihomObj₀Equiv_symm g
    have h₂ : F.app _ x = ((pre (rexFunctors κ A.obj X.obj).ι).app _).app _
      ((curry (MonoidalClosed.comp A.obj X.obj Y.obj)).app _ ((rexι hX hY).app _ x)) := rfl
    rw [h₂, h₁, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, ← hg,
      Equiv.apply_symm_apply]
  obtain ⟨G, hG⟩ := exists_comp_ihom_map_fullEnhancedSubcategory_ι_eq
    (P := fun x ↦ PreservesCardinalSmallColimits (ihomObj₀Equiv A.obj Y.obj x) κ) F fun x a ↦ by
      have := preservesCardinalSmallColimits_rexι hX hY x
      have := rexFunctors.preserves a
      rw [hF, NatTrans.comp_app, ConcreteCategory.comp_apply]
      have h := ihomObj₀Equiv_ihom_map_app A.obj (ihomObj₀Equiv _ _ ((rexι hX hY).app _ x)) a.val
      exact h ▸ inferInstance
  have hG₀ (x) : PreservesCardinalSmallColimits (ihomObj₀Equiv _ _ (G.app _ x)) κ := by
    have := preservesCardinalSmallColimits_rexι hX hY x
    refine (rexFunctors.preservesCardinalSmallColimits_iff _).2 fun a ↦ ?_
    have h := ihomObj₀Equiv_ihom_map_app (rexFunctors κ A.obj X.obj : SSet)
      (rexFunctors κ A.obj Y.obj).ι (G.app _ x)
    rw [← Category.assoc, ← h, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hG, hF,
      Category.assoc, ihom_map_evalAt]
    infer_instance
  have hG₁ (x) : (Edge.mk' (G.app _ x)).IsEquivalence := by
    have h' (a) : (F ≫ evalAt a _).app _ x =
        (G ≫ evalAt a _ ≫ (rexFunctors κ A.obj Y.obj).ι).app _ x := by
      rw [← hG, Category.assoc, ihom_map_evalAt]
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun a ↦ ?_
    refine (Edge.isEquivalence_map_iff_of_isFullyFaithful (rexFunctors κ A.obj Y.obj).ι _).1 ?_
    have h := (((isEquivalence_rexι hX hY x).map
      (curry (MonoidalClosed.comp A.obj X.obj Y.obj))).map
        ((pre (rexFunctors κ A.obj X.obj).ι).app ((ihom A.obj).obj Y.obj))).map (evalAt a _)
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h
    exact h' a
  obtain ⟨φ, hφ⟩ := exists_comp_rexι_eq (hA.rexFunctors hκ hX) (hA.rexFunctors hκ hY) G hG₀ hG₁
  exact ⟨φ, by rw [reassoc_of% hφ, hG]⟩

/-- The action of `rexIhom` on mapping spaces. -/
noncomputable def rexIhomMap : sHom (rexMk X hX) (rexMk Y hY) ⟶
    sHom (rexIhomObj hκ hA hX) (rexIhomObj hκ hA hY) :=
  (exists_rexIhomMap hκ hA hX hY).choose

/-- The action of `rexIhom` on mapping spaces is a restriction of the action of `Fun(A, -)`. -/
@[reassoc]
lemma rexIhomMap_rexι : rexIhomMap hκ hA hX hY ≫
    rexι (hA.rexFunctors hκ hX) (hA.rexFunctors hκ hY) ≫
      (ihom _).map (rexFunctors κ A.obj Y.obj).ι =
        rexι hX hY ≫ curry (MonoidalClosed.comp A.obj X.obj Y.obj) ≫
          (pre (rexFunctors κ A.obj X.obj).ι).app _ :=
  (exists_rexIhomMap hκ hA hX hY).choose_spec

/-- **The internal hom.** The simplicial functor `Y ↦ rexFunctors κ A Y`. -/
@[expose]
noncomputable def rexIhom : EnrichedFunctor SSet.{w + 1} (RexSimplicial.{w, w + 1} κ)
    (RexSimplicial.{w, w + 1} κ) :=
  EnrichedFunctor.ofMono
    ((toSSet (IsRexObject.{w, w + 1} κ) (preservesCardinalSmallColimits κ)).comp SSet
      (ihomEnriched A.obj))
    (toSSet (IsRexObject.{w, w + 1} κ) (preservesCardinalSmallColimits κ))
    (fun Y ↦ rexIhomObj hκ hA Y.property)
    (fun Y ↦ (rexFunctors κ A.obj (toQCat.obj Y.obj.obj).obj).ι)
    (fun K Y ↦ by
      have := Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction K)
      exact inferInstanceAs (Mono ((ihom K).map
        (rexFunctors κ A.obj (toQCat.obj Y.obj.obj).obj).ι)))
    (fun X Y ↦ rexIhomMap hκ hA X.property Y.property)
    (fun X Y ↦ by
      refine (congrArg (_ ≫ _ ≫ ·) (eHomWhiskerLeft_eq _ _)).trans
        ((rexIhomMap_rexι hκ hA X.property Y.property).trans ?_)
      refine (congrArg (_ ≫ _ ≫ ·) (eHomWhiskerRight_eq _ _).symm).trans ?_
      exact (Category.assoc _ _ _).symm)

@[simp]
lemma rexIhom_obj : (rexIhom hκ hA).obj (rexMk Y hY) = rexIhomObj hκ hA hY := (rfl)

/-- On mapping spaces the internal hom is a restriction of the simplicial functor `Fun(A, -)`. -/
@[reassoc]
lemma rexIhom_map_rexι : (rexIhom hκ hA).map (rexMk X hX) (rexMk Y hY) ≫
    rexι (hA.rexFunctors hκ hX) (hA.rexFunctors hκ hY) ≫
      (ihom _).map (rexFunctors κ A.obj Y.obj).ι =
        rexι hX hY ≫ curry (MonoidalClosed.comp A.obj X.obj Y.obj) ≫
          (pre (rexFunctors κ A.obj X.obj).ι).app _ :=
  rexIhomMap_rexι hκ hA hX hY

end SSet

end
