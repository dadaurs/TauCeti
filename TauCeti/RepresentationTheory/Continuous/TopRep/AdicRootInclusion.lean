/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicRootTorus
public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicTorus
public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebraRestriction
public import TauCeti.RingTheory.AdicCompletion.LaurentDiagonal

/-!
# The integral summand of a completed q-torus tower

Both the inclusion of the completed Laurent algebra and the linear restriction
to integral weights intertwine the lattice actions. Every coefficientwise
endomorphism of the tower also intertwines its action.
-/

public noncomputable section

namespace TopRep

open CategoryTheory PadicInt PadicInt.AdicRoots AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (u : AdicRoots p I)
  (ht : t = I.adicTopology) (hI : I.FG) [T2Space R] (ι : Type*) [Fintype ι]

local notation "X" => adicTorus ht u.prime_mem u.sub_mem ι
local notation "Y" => adicRootTorus u ht hI ι
local notation "E" => integralExponent p ι
local notation "W" => (ι → Localization.Away (p : ℤ))

/-- Include the completed integral torus in its tower of roots. -/
def rootInclusion : X ⟶ Y :=
  ConcreteCategory.ofHom (C := TopRep R _) {
    toLinearMap := (I.extendedIdealCompletionMap (mapDomainAlgHom R R E)).toLinearMap
    cont := LinearMap.continuous_adicModuleTopology _ I
    isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun x ↦ by
      change I.extendedIdealCompletion (AddMonoidAlgebra R (ι → ℤ)) at x
      change I.extendedIdealCompletionMap (mapDomainAlgHom R R E)
        (completedAdicTorusAction ht u.prime_mem u.sub_mem g x) =
        u.completedAction ht hI g (I.extendedIdealCompletionMap (mapDomainAlgHom R R E) x)
      apply completedCoeff_ext I
      intro m
      rw [completedCoeff_rootAction]
      by_cases h : m ∈ Set.range E
      · obtain ⟨z, rfl⟩ := h
        rw [completedCoeff_mapDomain I E (integralExponent_injective p ι),
          completedCoeff_mapDomain I E (integralExponent_injective p ι),
          completedCoeff_adicTorusAction, weight_integral]
      · rw [completedCoeff_mapDomain_of_notMem I E h, completedCoeff_mapDomain_of_notMem I E h,
          mul_zero] }

theorem rootInclusion_apply (x : (X).V) :
    (rootInclusion u ht hI ι).hom x =
      I.extendedIdealCompletionMap (mapDomainAlgHom R R E) x := (rfl)

/-- Retain only integral exponents. -/
def rootProjection : Y ⟶ X :=
  ConcreteCategory.ofHom (C := TopRep R _) {
    toLinearMap := completedRestriction I E (integralExponent_injective p ι)
    cont := LinearMap.continuous_adicModuleTopology _ I
    isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun x ↦ by
      change I.extendedIdealCompletion (AddMonoidAlgebra R W) at x
      change completedRestriction I E (integralExponent_injective p ι)
        (u.completedAction ht hI g x) = completedAdicTorusAction ht u.prime_mem u.sub_mem g
          (completedRestriction I E (integralExponent_injective p ι) x)
      apply completedCoeff_ext I
      intro m
      rw [completedCoeff_restriction, completedCoeff_rootAction, weight_integral,
        completedCoeff_adicTorusAction, completedCoeff_restriction] }

theorem rootProjection_apply (x : (Y).V) :
    (rootProjection u ht hI ι).hom x =
      completedRestriction I E (integralExponent_injective p ι) x := (rfl)

theorem rootInclusion_projection :
    rootInclusion u ht hI ι ≫ rootProjection u ht hI ι = 𝟙 (X) := by
  ext x
  exact completedRestriction_mapDomain I E (integralExponent_injective p ι) x

/-- Equivariant diagonal operator on the tower. -/
def rootDiagonal (w : W → R) : Y ⟶ Y :=
  ConcreteCategory.ofHom (C := TopRep R _) {
    toLinearMap := completedDiagonal I w
    cont := LinearMap.continuous_adicModuleTopology _ I
    isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun x ↦ by
      change I.extendedIdealCompletion (AddMonoidAlgebra R W) at x
      change completedDiagonal I w (u.completedAction ht hI g x) =
        u.completedAction ht hI g (completedDiagonal I w x)
      apply completedCoeff_ext I
      intro m
      rw [completedCoeff_completedDiagonal, completedCoeff_rootAction,
        completedCoeff_rootAction, completedCoeff_completedDiagonal, mul_left_comm] }

theorem rootDiagonal_apply (w : W → R) (x : (Y).V) :
    (rootDiagonal u ht hI ι w).hom x = completedDiagonal I w x := (rfl)

end TopRep
