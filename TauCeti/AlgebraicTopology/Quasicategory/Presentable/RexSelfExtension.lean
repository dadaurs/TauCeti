/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexExtension
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.HomotopyCategoryCriterion
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.InternalHom
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexAccessible

/-!
# The canonical endofunctor of `Rex_κ`

The functor `SSet.replacementToRex` from simplicial sets with marked cocones to `Rex_κ` extends to
an endofunctor of `Rex_κ` that preserves small colimits. We show that this endofunctor is an
equivalence. Indeed, every quasicategory with `κ`-small colimits, with all its colimit cocones
marked, is saturated, so that it is equivalent to its saturated replacement.

## Main results

* `SSet.equivalentFunctors_nerveMap_rexMarking_comp_replacementToRex`: the functor from the ordinary
  category of quasicategories with `κ`-small colimits to `Rex_κ` is equivalent to its composite with
  the marking and the replacement.
* `SSet.isCategoricalEquivalence_of_extension_replacementToRex`: the equivalence.
-/

public section

open CategoryTheory Limits Simplicial Opposite SimplicialCategory SimplicialNerve

universe w

namespace SSet

open CatInftyΔ QCat

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{w}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{w}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)

private lemma isCategoricalEquivalence_of_iso {X Y : QCat.{w}} (u : X.obj ≅ Y.obj) :
    IsCategoricalEquivalence (X := X) (Y := Y) (ObjectProperty.homMk u.hom) :=
  have : IsIso (ObjectProperty.homMk u.hom : X ⟶ Y) :=
    ⟨ObjectProperty.homMk u.inv, ObjectProperty.hom_ext _ u.hom_inv_id,
      ObjectProperty.hom_ext _ u.inv_hom_id⟩
  .of_isIso _

private lemma preservesColimitsOfShapes_of_iso {ι : Type*} (K : ι → SSet.{w}) {X Y : SSet.{w}}
    [hX : Quasicategory X] [hY : Quasicategory Y] (u : X ≅ Y) :
    PreservesColimitsOfShapes K u.hom :=
  (isCategoricalEquivalence_of_iso (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) u).preservesColimitsOfShapes K

private lemma nerveInverted_fromNerve_iff {C : Type (w + 1)} [Category.{w} C]
    [SimplicialCategory C] [Quasicategory (SimplicialNerve C)] {x y : C} (f : x ⟶ y) :
    nerveInverted (fromNerve C) f ↔ (edgeMk f).IsEquivalence :=
  Edge.isEquivalence_iff_of_edge_eq (edgeMk_edge f).symm

/-- The marked cocones of the universe lift. -/
private lemma marked_uliftFunctor_rexMarking (Y : RexSimplicial.{w, w} κ) {i : ι}
    (m : ((ShapeMarked.uliftFunctor.{w, w} e).obj ((rexMarking e hK).functor.obj Y)).Label i) :
    ((ShapeMarked.uliftFunctor.{w, w} e).obj ((rexMarking e hK).functor.obj Y)).marked m =
      ((selfModel e i).hom ≫ (ShapeMarked.uliftLabelEquiv e _ i m).val) ≫
        uliftFunctorTrivial.{w, w}.inv.app _ :=
  (ShapeMarked.marked_uliftFunctor e _ m).trans
    ((selfModel_hom_comp e _).symm.trans (Category.assoc _ _ _).symm)

/-- Quasicategories with `κ`-small colimits are saturated if all colimit cocones are marked. -/
lemma saturated_rexMarking (Y : RexSimplicial.{w, w} κ) :
    saturated e ((rexMarking e hK).functor.obj Y) := by
  let Y' : QCat.{w} := toQCat.obj Y.obj.obj
  have : Quasicategory Y'.obj := Y'.property
  have hY : IsRexObject.{w, w} κ Y' := Y.property
  let u : Y'.obj ≅ uliftFunctor.{w}.obj Y'.obj := (uliftFunctorTrivial.{w, w}.app Y'.obj).symm
  have hu : Quasicategory (uliftFunctor.{w}.obj Y'.obj) := inferInstance
  refine ⟨hu, fun {i} m ↦ ?_, fun {i} f ↦ ?_⟩
  · refine (congrArg IsColimitCocone (marked_uliftFunctor_rexMarking e hK Y m)).mpr ?_
    exact preservesColimitsOfShapes_of_iso K u i _
      (ShapeMarked.uliftLabelEquiv e ((rexMarking e hK).functor.obj Y) i m).property
  · obtain ⟨φ, hφ, hφ'⟩ := (hK.hasColimitsOfShapes_iff _).2 hY.hasCardinalSmallColimits i
      (f ≫ u.inv)
    let m : ((ShapeMarked.uliftFunctor.{w, w} e).obj ((rexMarking e hK).functor.obj Y)).Label i :=
      ⟨⟨(selfModel e i).inv ≫ φ, (congrArg IsColimitCocone (Iso.hom_inv_id_assoc _ _)).mpr hφ'⟩⟩
    refine ⟨m, (congrArg (join.inl _ _ ≫ ·) (marked_uliftFunctor_rexMarking e hK Y m)).trans ?_⟩
    refine (congrArg (fun a ↦ join.inl _ _ ≫ a ≫ u.hom) (Iso.hom_inv_id_assoc _ φ)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.hom) hφ).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) u.inv_hom_id).trans (Category.comp_id _))

/-- The functor that marks all colimit cocones, as a functor to saturated objects. -/
private noncomputable def saturatedMarking :
    RexSimplicial.{w, w} κ ⥤ (saturated e).FullSubcategory :=
  (saturated e).lift (rexMarking e hK).functor (saturated_rexMarking e hK)

private lemma rexHom_congr {X Y : QCat.{w}} (hX : IsRexObject.{w, w} κ X)
    (hY : IsRexObject.{w, w} κ Y) {F G : X ⟶ Y} (hF : PreservesCardinalSmallColimits F.hom κ)
    (hG : PreservesCardinalSmallColimits G.hom κ) (h : F = G) :
    rexHom hX hY F hF = rexHom hX hY G hG := by
  subst h
  rfl

/-- The universe lift, as an isomorphism of quasicategories. -/
private noncomputable def upIso (Y : RexSimplicial.{w, w} κ) : (toQCat.obj Y.obj.obj).obj ≅
    (saturatedQCat e ((saturatedMarking e hK).obj Y)).obj :=
  (uliftFunctorTrivial.{w, w}.app (toQCat.obj Y.obj.obj).obj).symm

private lemma preservesCardinalSmallColimits_upIso (Y : RexSimplicial.{w, w} κ) :
    PreservesCardinalSmallColimits (upIso e hK Y).hom κ :=
  have := (toQCat.obj Y.obj.obj).property
  have := (saturatedQCat e ((saturatedMarking e hK).obj Y)).property
  have : (toQCat.obj Y.obj.obj).obj.HasCardinalSmallColimits κ :=
    Y.property.hasCardinalSmallColimits
  (hK.preservesColimitsOfShapes_iff _).1 (preservesColimitsOfShapes_of_iso K _)

/-- Each object of `Rex_κ` is isomorphic to its saturated model. -/
private noncomputable def toSaturatedMarking :
    𝟭 (RexSimplicial.{w, w} κ) ⟶ saturatedMarking e hK ⋙ saturatedToRex e hκ hK where
  app Y := rexHom (X := toQCat.obj Y.obj.obj) Y.property (isRexObject_saturatedQCat hκ hK _)
    (ObjectProperty.homMk (upIso e hK Y).hom) (preservesCardinalSmallColimits_upIso e hK Y)
  naturality Y Y' f := by
    obtain ⟨F, hF, rfl⟩ : ∃ F hF, rexHom (X := toQCat.obj Y.obj.obj) (Y := toQCat.obj Y'.obj.obj)
      Y.property Y'.property F hF = f := ⟨toQCat.map f.hom.hom, f.hom.property, rfl⟩
    refine rexHom_congr _ _ (F := F ≫ ObjectProperty.homMk (upIso e hK Y').hom)
      (G := ObjectProperty.homMk (upIso e hK Y).hom ≫ saturatedQCatMap e
        ((saturatedMarking e hK).map (rexHom Y.property Y'.property F hF))) _ _
      (ObjectProperty.hom_ext _ ?_)
    refine (uliftFunctorTrivial.{w, w}.inv.naturality F.hom).trans ?_
    exact congrArg (fun a ↦ (upIso e hK Y).hom ≫ uliftFunctor.{w}.map a)
      (underlyingFunctor_map_rexHom Y.property Y'.property F hF).symm

variable {L : ShapeMarked T ⥤ (saturated e).FullSubcategory}
  (η : 𝟭 _ ⟶ L ⋙ (saturated e).ι) (hη : ∀ A, IsColimitCellular e (η.app A))

include hη in
/-- Marking the colimit cocones and forming the saturated replacement gives back the quasicategories
with `κ`-small colimits, up to equivalence. -/
theorem equivalentFunctors_nerveMap_rexMarking_comp_replacementToRex :
    EquivalentFunctors (nerveMap (rexMarking e hK).functor ≫ replacementToRex e hκ hK L)
      (fromNerve (RexSimplicial.{w, w} κ)) := by
  let P := fromNerve (RexSimplicial.{w, w} κ)
  let M := saturatedMarking e hK
  let S := saturatedToRex e hκ hK
  -- The replacement of a saturated object.
  let β : M ⟶ (rexMarking e hK).functor ⋙ L :=
    { app Y := ObjectProperty.homMk (η.app ((rexMarking e hK).functor.obj Y))
      naturality Y Y' f := ObjectProperty.hom_ext _
        (η.naturality ((rexMarking e hK).functor.map f)) }
  have h₁ : EquivalentFunctors (nerveMap (M ⋙ S) ≫ P)
      (nerveMap (((rexMarking e hK).functor ⋙ L) ⋙ S) ≫ P) :=
    equivalentFunctors_nerveMap_comp (Functor.whiskerRight β S) fun Y ↦
      (nerveInverted_fromNerve_iff _).2 (by
        refine (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 ?_
        refine (congrArg (fun a ↦ IsIso a) (saturatedHom_def e hκ hK (β.app Y))).mp ?_
        exact isIso_saturatedHom_of_cellular e hκ hK (β.app Y) (hη _))
  have h₂ : EquivalentFunctors (nerveMap (𝟭 _) ≫ P) (nerveMap (M ⋙ S) ≫ P) :=
    equivalentFunctors_nerveMap_comp (toSaturatedMarking e hκ hK) fun Y ↦
      (nerveInverted_fromNerve_iff _).2 ((congrArg Edge.IsEquivalence
        (edgeEquiv_symm_eq_edgeMk_rexHom Y.property (isRexObject_saturatedQCat hκ hK (M.obj Y)) _
          (preservesCardinalSmallColimits_upIso e hK Y))).mp
        (isEquivalence_edgeEquiv_rexCardinal
          (isCategoricalEquivalence_of_iso (X := toQCat.obj Y.obj.obj) (upIso e hK Y)) Y.property
            (isRexObject_saturatedQCat hκ hK (M.obj Y))))
  refine .trans (.of_eq ?_) ((h₂.trans h₁).symm.trans (.of_eq (Category.id_comp P)))
  rw [replacementToRex_eq]
  rfl

include hη in
/-- **The extension of `SSet.replacementToRex` to an endofunctor of `Rex_κ` is an equivalence.** -/
theorem isCategoricalEquivalence_of_extension_replacementToRex [Fact κ.IsRegular]
    {R : RexCardinal.{w, w} κ ⟶ RexCardinal.{w, w} κ} [PreservesColimitsOfSize.{w, w + 1} R]
    (hR : EquivalentFunctors (fromNerve _ ≫ R)
      (nerveMap (rexMarking e hK).functor ≫ replacementToRex e hκ hK L)) :
    IsCategoricalEquivalence (X := ⟨RexCardinal.{w, w} κ, inferInstance⟩)
      (Y := ⟨RexCardinal.{w, w} κ, inferInstance⟩) (ObjectProperty.homMk R) := by
  let E : QCat.{w + 1} := ⟨RexCardinal.{w, w} κ, inferInstance⟩
  have : IsPresentable.{w, w + 1} E.obj := isPresentable_rexCardinal.{w, w} hκ
  let N : QCat.{w + 1} := ⟨nerve (RexSimplicial.{w, w} κ), inferInstance⟩
  have hR' : PreservesColimitsOfSize.{w, w + 1}
    (ObjectProperty.homMk R : E ⟶ E).hom := ‹PreservesColimitsOfSize.{w, w + 1} R›
  exact isCategoricalEquivalence_of_equivalentFunctors_comp.{w, w + 1} (N := N) (E := E)
    (ObjectProperty.homMk (fromNerve (RexSimplicial.{w, w} κ)))
    (fun x ↦ ⟨nerveEquiv.symm (vertexEquiv _ x), 
      (vertexEquiv_symm_apply _ _).symm.trans ((vertexEquiv _).symm_apply_apply x)⟩)
    (fun {a b} e' ↦ by
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
      obtain ⟨f, hf⟩ := edgeMk_surjective (e'.ofEq (vertexEquiv_symm_apply _ a).symm
        (vertexEquiv_symm_apply _ b).symm)
      exact ⟨nerve.edgeMk f, Edge.ext ((edgeMk_edge f).symm.trans
        ((congrArg Edge.edge hf).trans (Edge.ofEq_edge _ _ _)))⟩) (ObjectProperty.homMk R)
    (hR.trans (equivalentFunctors_nerveMap_rexMarking_comp_replacementToRex e hκ hK η hη))

end SSet
