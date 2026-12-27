/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebra

/-!
# Completed monoid algebras of submonoids

If a monoid homomorphism identifies its source with a specified subset of the
target, the induced map on completed algebras is extension by zero after
reindexing the completed coefficient family.
-/

public noncomputable section

namespace AddMonoidAlgebra

open DirectSum

variable {R M N : Type*} [CommRing R] [AddMonoid M] [AddMonoid N]
  (I : Ideal R) {P : N → Prop} (e : M ≃ Subtype P)

/-- Expand coefficients using another indexing of the monoid. -/
def completedReindexEquiv {J : Type*} (d : M ≃ J) :
    I.extendedIdealCompletion (AddMonoidAlgebra R M) ≃ₗ[R] AdicCompletion I (⨁ _ : J, R) :=
  (completedCoefficientEquiv I).trans
    ((AdicCompletion.congr I (lequivCongrLeft R (M := fun _ ↦ R) d)).restrictScalars R)

theorem completedReindexEquiv_apply {J : Type*} (d : M ≃ J)
    (b : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    completedReindexEquiv I d b =
      AdicCompletion.map I (lequivCongrLeft R (M := fun _ ↦ R) d).toLinearMap
        (completedCoefficientEquiv I b) :=
  AdicCompletion.congr_apply I (lequivCongrLeft R (M := fun _ ↦ R) d) _

variable [DecidableEq N] (f : M →+ N) (hf : ∀ m, (e m).val = f m)

include hf in
private theorem coefficient_mapDomain :
    (coefficientEquiv (R := R)).toLinearMap.comp (mapDomainAlgHom R R f).toLinearMap =
      (DirectSum.toModule R _ _ (fun j : Subtype P ↦ lof R N (fun _ ↦ R) j.val)).comp
        ((lequivCongrLeft R (M := fun _ ↦ R) e).toLinearMap.comp coefficientEquiv.toLinearMap) := by
  classical
  apply LinearMap.ext
  intro b
  induction b using induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single m r =>
    obtain ⟨j, rfl⟩ := e.symm.surjective m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply,
      mapDomainAlgHom_apply, mapDomain_single, coefficientEquiv_apply, toDirectSum_single]
    rw [← hf, e.apply_symm_apply]
    change DirectSum.of _ j.val r =
      DirectSum.toModule R _ _ (fun j : Subtype P ↦ lof R N (fun _ ↦ R) j.val)
        (lequivCongrLeft R (M := fun _ ↦ R) e (lof R M (fun _ ↦ R) (e.symm j) r))
    rw [lequivCongrLeft_lof R (M := fun _ ↦ R) (e := e) (k := j) rfl r r rfl, toModule_lof]
    rfl

include hf in
/-- A completed inclusion of exponent monoids extends coefficients by zero. -/
theorem completedCoefficientEquiv_mapDomain (b : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    completedCoefficientEquiv I (I.extendedIdealCompletionMap (mapDomainAlgHom R R f) b) =
      AdicCompletion.map I
        (DirectSum.toModule R _ _ (fun j : Subtype P ↦ lof R N (fun _ ↦ R) j.val))
        (completedReindexEquiv I e b) := by
  rw [completedCoefficientEquiv_apply, I.extendedIdealCompletionEquiv_symm_map,
    completedReindexEquiv_apply, completedCoefficientEquiv_apply,
    AdicCompletion.map_comp_apply, AdicCompletion.map_comp_apply,
    AdicCompletion.map_comp_apply, coefficient_mapDomain e f hf]
  rfl

end AddMonoidAlgebra
