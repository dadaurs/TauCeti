/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConePreservation
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.OppositeCone
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Op
import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Shrink

/-!
# Limit sketches as colimit sketches on the opposite

Let `W` be a class of small cones in a simplicial set `K`. The opposites of these cones are cocones
in `K.op`, so that `K.op` becomes a colimit sketch. A functor `K.op ⟶ D` is the same as a functor
`K ⟶ D.op`, and it takes the distinguished cocones to colimit cocones exactly when the
corresponding functor takes the cones in `W` to limit cones. Hence the opposite of the quasicategory
of continuous functors `K.op ⟶ D` is the quasicategory of functors `K ⟶ D.op` which preserve the
cones in `W`.

## Main definitions

* `SSet.opTranspose f`: the functor `K ⟶ D.op` corresponding to `f : K.op ⟶ D`.
* `SSet.ColimitSketch.ofCones W`: the colimit sketch on `K.op` given by `W`.
* `SSet.ColimitSketch.functorsOfConesIso`: the opposite of the continuous functors on it.

## Main results

* `SSet.ColimitSketch.isContinuous_ofCones_iff`: continuity in terms of limit cones.

## References

* J. Lurie, *Higher Topos Theory*, §5.3.6.
-/

public section

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {K C D : SSet.{u}}

/-- The functor `K ⟶ D.op` corresponding to a functor `K.op ⟶ D`. -/
@[expose] noncomputable def opTranspose (f : K.op ⟶ D) : K ⟶ D.op :=
  (opFunctorCompOpFunctorIso.app K).inv ≫ opFunctor.map f

lemma opTranspose_comp (f : K.op ⟶ C) (g : C ⟶ D) :
    opTranspose (f ≫ g) = opTranspose f ≫ opFunctor.map g := by
  rw [opTranspose, opTranspose, Functor.map_comp, Category.assoc]

/-- A functor is recovered from its transpose. -/
lemma map_opTranspose (f : K.op ⟶ D) :
    opFunctor.map (opTranspose f) ≫ (opFunctorCompOpFunctorIso.app D).hom = f := by
  have h := opFunctorCompOpFunctorIso.hom.naturality f
  rw [opTranspose, Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) ?_).trans (Category.id_comp f))
  ext n x
  rfl

variable (K D) in
/-- The opposite of the quasicategory of functors `K.op ⟶ D` is the quasicategory of functors
`K ⟶ D.op`. -/
noncomputable def ihomOpTransposeIso : ((ihom K.op).obj D).op ≅ (ihom K).obj D.op :=
  ihomOpIso K.op D ≪≫
    { hom := (pre (opFunctorCompOpFunctorIso.app K).inv).app D.op
      inv := (pre (opFunctorCompOpFunctorIso.app K).hom).app D.op
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
        rfl }

/-- `SSet.ihomOpTransposeIso` is natural in the source. -/
@[reassoc]
lemma opFunctor_map_pre_app_comp_ihomOpTransposeIso_hom {A : SSet.{u}} (k : K ⟶ A) :
    opFunctor.map ((pre (opFunctor.map k)).app D) ≫ (ihomOpTransposeIso K D).hom =
      (ihomOpTransposeIso A D).hom ≫ (pre k).app D.op := by
  rw [ihomOpTransposeIso, ihomOpTransposeIso, Iso.trans_hom, Iso.trans_hom,
    opFunctor_map_pre_app_comp_ihomOpIso_hom_assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have h := opFunctorCompOpFunctorIso.inv.naturality k
  have h' {T U V : SSet.{u}} (f : T ⟶ U) (g : U ⟶ V) :
      (pre g).app D.op ≫ (pre f).app D.op = (pre (f ≫ g)).app D.op := by
    rw [← NatTrans.comp_app, ← pre_map]
  exact (h' _ _).trans ((congrArg (fun f ↦ (pre f).app D.op) h.symm).trans (h' _ _).symm)

lemma ihomObj₀Equiv_ihomOpTransposeIso (F : ((ihom K.op).obj D) _⦋0⦌) :
    ihomObj₀Equiv _ _ ((ihomOpTransposeIso K D).hom.app _ (opObjEquiv.symm F)) =
      opTranspose (ihomObj₀Equiv _ _ F) := by
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
  rw [ihomOpTransposeIso, Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ihomOpIso_hom_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
  exact (congrArg _ (pre_app_app_ihomObj₀Equiv_symm _ _)).trans (Equiv.apply_symm_apply _ _)

lemma ihomOpTransposeIso_hom_comp_evalAt (k : K _⦋0⦌) :
    (ihomOpTransposeIso K D).hom ≫ evalAt k D.op =
      opFunctor.map (evalAt (opObjEquiv.symm k) D) := by
  rw [ihomOpTransposeIso, Iso.trans_hom, Category.assoc, pre_app_comp_evalAt,
    ← ihomOpIso_hom_comp_evalAt]
  rfl

end SSet

namespace SSet.ColimitSketch

variable {K C D : SSet.{w + 1}}

/-- The colimit sketch on `K.op` whose distinguished cocones are the opposites of the cones in
`W`. -/
@[expose] noncomputable def ofCones (W : ConeClass K) : ColimitSketch smallShape.{w, w + 1} where
  carrier := K.op
  rel i φ := ∃ (J : SSet.{w + 1}) (q : J ⟶ K) (e : (slice q) _⦋0⦌) (_ : e ∈ W q)
    (t : smallShape.{w, w + 1} i ≅ J.op),
      φ = join.map t.hom (𝟙 _) ≫ (coslice.objEquiv (slice.opCocone e)).val

variable {W : ConeClass K}
  (hW : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))
include hW

omit hW in
private lemma isColimitCocone_comp_iso_iff {L : SSet.{w + 1}} (φ : join L Δ[0] ⟶ C) (e : C ≅ D) :
    IsColimitCocone (φ ≫ e.hom) ↔ IsColimitCocone φ := by
  let c := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [← hc, isColimitCocone_comp_iff c _ (Category.id_comp _), isColimitCocone_iff]
  exact coslice.isColimit_map_iff_of_isIso (𝟙 L) e.hom _ c

/-- The opposite of a functor on `K` is continuous exactly when the functor takes the cones in `W`
to limit cones. -/
lemma isContinuous_ofCones_map_iff (g : K ⟶ C) :
    (ofCones W).IsContinuous (opFunctor.map g) ↔ PreservesCones W g := by
  have key {J : SSet.{w + 1}} (q : J ⟶ K) (e : (slice q) _⦋0⦌) {i : SSet.{w}}
      (t : smallShape.{w, w + 1} i ≅ J.op) : IsColimitCocone ((join.map t.hom (𝟙 _) ≫
        (coslice.objEquiv (slice.opCocone e)).val) ≫ opFunctor.map g) ↔
          slice.IsLimit (q ≫ g) ((slice.map (𝟙 J) g (Category.id_comp _)).app _ e) := by
    rw [Category.assoc, isColimitCocone_map_comp_iff]
    exact (isColimitCocone_comp_iff _ _ _).trans
      (slice.isLimit_map_iff_isColimit_opCocone g _ (Category.id_comp _) e).symm
  rw [preservesCones_iff]
  refine ⟨fun h J q e he ↦ ?_, fun h i φ ⟨J, q, e, he, t, hφ⟩ ↦ ?_⟩
  · have := hW q ⟨e, he⟩
    have : Small.{w} (Σ n : ℕ, J.op _⦋n⦌) := this
    obtain ⟨i, ⟨t⟩⟩ := exists_iso_uliftFunctor_obj.{w, w + 1} J.op
    exact (key q e (i := i) t).1 (h i _ ⟨J, q, e, he, t, rfl⟩)
  · rw [hφ]
    exact (key q e t).2 (h q e he)

/-- A functor on `K.op` is continuous exactly when the corresponding functor on `K` takes the cones
in `W` to limit cones. -/
theorem isContinuous_ofCones_iff (f : K.op ⟶ D) :
    (ofCones W).IsContinuous f ↔ PreservesCones W (opTranspose f) := by
  rw [← isContinuous_ofCones_map_iff hW]
  refine forall_congr' fun i ↦ forall₂_congr fun φ _ ↦ ?_
  refine (iff_of_eq (congrArg IsColimitCocone ?_)).trans
    (isColimitCocone_comp_iso_iff (φ ≫ opFunctor.map (opTranspose f))
      (opFunctorCompOpFunctorIso.app D))
  exact (congrArg (φ ≫ ·) (map_opTranspose f).symm).trans (Category.assoc _ _ _).symm

variable (D) in
/-- The opposite of the quasicategory of continuous functors `K.op ⟶ D` is the quasicategory of
functors `K ⟶ D.op` which preserve the cones in `W`. -/
noncomputable def functorsOfConesIso
    (hW : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌)) :
    ((ofCones W).functors D : SSet).op ≅ conePreserving W D.op :=
  fullEnhancedSubcategory.opIso (X := (ihom K.op).obj D) _ ≪≫
    fullEnhancedSubcategory.isoOfIso (ihomOpTransposeIso K D)
      (Q := fun F ↦ PreservesCones W (ihomObj₀Equiv K D.op F)) (fun F ↦ by
        obtain ⟨F, rfl⟩ := opObjEquiv.symm.surjective F
        rw [ihomObj₀Equiv_ihomOpTransposeIso]
        exact isContinuous_ofCones_iff hW _) ≪≫
    Subcomplex.eqToIso conePreserving.eq_fullEnhancedSubcategory.symm

@[reassoc]
lemma functorsOfConesIso_hom_ι :
    (functorsOfConesIso D hW).hom ≫ (conePreserving W D.op).ι =
      opFunctor.map ((ofCones W).functors D).ι ≫ (ihomOpTransposeIso K D).hom := by
  have h := fullEnhancedSubcategory.isoOfIso_hom_ι (ihomOpTransposeIso K D)
    (P := fun F ↦ (ofCones W).IsContinuous (ihomObj₀Equiv K.op D (opObjEquiv F)))
    (Q := fun F ↦ PreservesCones W (ihomObj₀Equiv K D.op F)) (fun F ↦ by
        obtain ⟨F, rfl⟩ := opObjEquiv.symm.surjective F
        rw [ihomObj₀Equiv_ihomOpTransposeIso]
        exact isContinuous_ofCones_iff hW _)
  refine (Category.assoc _ _ _).trans (.trans (congrArg (_ ≫ ·) h) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (fullEnhancedSubcategory.opIso_hom_ι (X := (ihom K.op).obj D) _))

end SSet.ColimitSketch
