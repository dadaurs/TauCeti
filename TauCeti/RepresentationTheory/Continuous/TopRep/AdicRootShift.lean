/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicRootShift
public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicRootInclusion

/-!
# Equivariance of the p-th power substitution on the root tower

The substitution sending every coordinate to its p-th power is invertible
on the fractional Laurent algebra. After completion it intertwines the
action for q^p on the source with the action for q on the target.
-/

public noncomputable section

namespace AddMonoidAlgebra

variable {R M N : Type*} [CommRing R] [AddMonoid M] [AddMonoid N]
  (I : Ideal R) [IsAdicComplete I R] (e : M ≃+ N)

/-- An additive equivalence of exponent groups gives an equivalence on completions
whose forward map is the completion of the corresponding algebra homomorphism. -/
def completedDomainEquiv :
    I.extendedIdealCompletion (AddMonoidAlgebra R M) ≃ₗ[R]
      I.extendedIdealCompletion (AddMonoidAlgebra R N) where
  __ := (I.extendedIdealCompletionMap (mapDomainAlgHom R R e.toAddMonoidHom)).toLinearMap
  invFun := completedRestriction I e.toAddMonoidHom e.injective
  left_inv := completedRestriction_mapDomain I e.toAddMonoidHom e.injective
  right_inv y := by
    apply completedCoeff_ext I
    intro n
    obtain ⟨m, rfl⟩ := e.surjective n
    exact (completedCoeff_mapDomain I e.toAddMonoidHom e.injective m _).trans
      (completedCoeff_restriction I e.toAddMonoidHom e.injective m y)

theorem completedDomainEquiv_apply (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) :
    completedDomainEquiv I e x =
      I.extendedIdealCompletionMap (mapDomainAlgHom R R e.toAddMonoidHom) x := (rfl)

theorem completedCoeff_domainEquiv (x : I.extendedIdealCompletion (AddMonoidAlgebra R M)) (m : M) :
    completedCoeff I (e m) (completedDomainEquiv I e x) = completedCoeff I m x :=
  completedCoeff_mapDomain I e.toAddMonoidHom e.injective m x

end AddMonoidAlgebra

namespace TopRep

open CategoryTheory PadicInt PadicInt.AdicRoots AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (u : AdicRoots p I)
  (ht : t = I.adicTopology) (hI : I.FG) [T2Space R] (ι : Type*) [Fintype ι]

local notation "Y₀" => adicRootTorus u ht hI ι
local notation "Z" => adicRootTorus u.shift ht hI ι
local notation "W" => (ι → Localization.Away (p : ℤ))

/-- Invertible substitution from the q^p tower to the q tower. -/
def rootShiftIso : Z ≅ Y₀ :=
  isoOfContinuousEquiv (completedDomainEquiv I (scaleExponent p ι))
    (LinearMap.continuous_adicModuleTopology _ I)
    (LinearMap.continuous_adicModuleTopology _ I) (fun g x ↦ by
      change I.extendedIdealCompletion (AddMonoidAlgebra R W) at x
      change completedDomainEquiv I (scaleExponent p ι) (u.shift.completedAction ht hI g x) =
        u.completedAction ht hI g (completedDomainEquiv I (scaleExponent p ι) x)
      apply completedCoeff_ext I
      intro m
      obtain ⟨a, rfl⟩ := (scaleExponent p ι).surjective m
      rw [completedCoeff_domainEquiv, completedCoeff_rootAction, completedCoeff_rootAction,
        completedCoeff_domainEquiv, shift_weight])

theorem rootShiftIso_hom_apply (x : (Z).V) :
    (rootShiftIso u ht hI ι).hom.hom x =
      I.extendedIdealCompletionMap (mapDomainAlgHom R R (scaleExponent p ι).toAddMonoidHom) x := by
  unfold rootShiftIso
  exact (isoOfContinuousEquiv_hom_apply (X := Z) (Y := Y₀) _ _ _ _ x).trans
    (completedDomainEquiv_apply I (scaleExponent p ι) x)

end TopRep
