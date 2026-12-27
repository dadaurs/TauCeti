/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebra

/-!
# Split inclusions of completed monoid algebras

An injective additive homomorphism induces a split injection after completion.
The section on coefficients is linear, without any multiplicativity assumption
on the operation of discarding the monomials outside the image.
-/

public noncomputable section

namespace AddMonoidAlgebra

open DirectSum

variable {R M N : Type*} [CommRing R] [AddMonoid M] [AddMonoid N]
  (I : Ideal R) (f : M →+ N) (hf : Function.Injective f)

/-- Linear restriction of the coefficients along a monoid inclusion. -/
def restrictDomain : AddMonoidAlgebra R N →ₗ[R] AddMonoidAlgebra R M where
  toFun := comapDomain f hf
  map_add' := comapDomain_add _ _
  map_smul' r x := by ext; simp

/-- Completed linear restriction of coefficients. -/
def completedRestriction :
    I.extendedIdealCompletion (AddMonoidAlgebra R N) →ₗ[R]
      I.extendedIdealCompletion (AddMonoidAlgebra R M) :=
  I.extendedIdealCompletionEquiv.toLinearMap.comp
    (((AdicCompletion.map I (restrictDomain f hf)).restrictScalars R).comp
      I.extendedIdealCompletionEquiv.symm.toLinearMap)

variable [IsAdicComplete I R]

private def coordinate (m : M) : AddMonoidAlgebra R M →ₗ[R] R :=
  (component R M (fun _ ↦ R) m).comp coefficientEquiv.toLinearMap

private theorem coordinate_apply (m : M) (a : AddMonoidAlgebra R M) :
    coordinate m a = a.coeff m := by
  rw [coordinate, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coefficientEquiv_apply]
  rfl

private theorem of_coeff (m : M) (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    AdicCompletion.of I R (completedCoeff I m x) =
      AdicCompletion.map I (coordinate m) (I.extendedIdealCompletionEquiv.symm x) := by
  rw [completedCoeff_apply, of_adicCoord I (fun _ : M ↦ R) m, completedCoefficientEquiv_apply,
    AdicCompletion.map_comp_apply]
  rfl

theorem completedCoeff_restriction (m : M)
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R N)) :
    completedCoeff I m (completedRestriction I f hf x) = completedCoeff I (f m) x := by
  have h : (coordinate (R := R) m).comp (restrictDomain f hf) = coordinate (f m) := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, coordinate_apply, coordinate_apply]
    rfl
  apply AdicCompletion.of_injective I
  simp only [of_coeff, completedRestriction, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply, LinearEquiv.symm_apply_apply,
    AdicCompletion.map_comp_apply, h]

include hf in
theorem completedCoeff_mapDomain (m : M)
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    completedCoeff I (f m) (I.extendedIdealCompletionMap (mapDomainAlgHom R R f) x) =
      completedCoeff I m x := by
  have h : (coordinate (R := R) (f m)).comp (mapDomainAlgHom R R f).toLinearMap =
      coordinate m := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, coordinate_apply, coordinate_apply]
    exact Finsupp.mapDomain_apply_of_injective hf a.coeff m
  apply AdicCompletion.of_injective I
  rw [of_coeff, of_coeff, Ideal.extendedIdealCompletionEquiv_symm_map,
    AdicCompletion.map_comp_apply, h]

theorem completedCoeff_mapDomain_of_notMem {n : N} (hn : n ∉ Set.range f)
    (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    completedCoeff I n (I.extendedIdealCompletionMap (mapDomainAlgHom R R f) x) = 0 := by
  have h : (coordinate (R := R) n).comp (mapDomainAlgHom R R f).toLinearMap = 0 := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, coordinate_apply, LinearMap.zero_apply]
    exact Finsupp.mapDomain_of_notMem_range a.coeff n hn
  apply AdicCompletion.of_injective I
  rw [of_coeff, Ideal.extendedIdealCompletionEquiv_symm_map,
    AdicCompletion.map_comp_apply, h, map_zero, map_zero, LinearMap.zero_apply]

theorem completedRestriction_mapDomain (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    completedRestriction I f hf (I.extendedIdealCompletionMap (mapDomainAlgHom R R f) x) = x :=
  completedCoeff_ext I fun m ↦ (completedCoeff_restriction I f hf m _).trans
    (completedCoeff_mapDomain I f hf m x)

end AddMonoidAlgebra
