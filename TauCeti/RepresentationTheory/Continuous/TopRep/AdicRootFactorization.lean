/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicRootInclusion
public import TauCeti.NumberTheory.Padics.AdicRootDivisibility

/-!
# Factoring the fractional projector through lattice differences

A nonintegral monomial admits at least one coordinate for which the action
difference divides q₀ − 1. Choosing one such coordinate for each monomial gives
a finite decomposition of the scaled fractional projector. All the factors
are continuous and equivariant, even when the tower has infinitely many weights.
-/

public noncomputable section

namespace TopRep

open CategoryTheory PadicInt PadicInt.AdicRoots AddMonoidAlgebra Multiplicative

variable {R : Type*} [CommRing R] [t : TopologicalSpace R]

/-- Each element of a commutative group acts equivariantly. -/
def commAction {G : Type*} [CommGroup G] (A : TopRep R G) (z : G) : A ⟶ A :=
  ConcreteCategory.ofHom (C := TopRep R G) {
    toContinuousLinearMap := A.ρ z
    isIntertwining' := fun g ↦ by
      change A.ρ z * A.ρ g = A.ρ g * A.ρ z
      rw [← map_mul, ← map_mul, mul_comm] }

theorem commAction_apply {G : Type*} [CommGroup G] (A : TopRep R G) (z : G) (x : A.V) :
    (commAction A z).hom x = A.ρ z x := (rfl)

private theorem sum_hom_apply {G : Type*} [Group G] {A : TopRep R G} {J : Type*}
    [Fintype J] (f : J → (A ⟶ A)) (x : A.V) :
    (∑ i, f i).hom.toContinuousLinearMap x = ∑ i, (f i).hom x :=
  map_sum (show (A ⟶ A) →+ A.V from
    ⟨⟨fun g ↦ g.hom x, rfl⟩, fun _ _ ↦ rfl⟩) _ _

variable {p : ℕ} [Fact p.Prime] {I : Ideal R}
  [IsAdicComplete I R] (u : AdicRoots p I)
  (ht : t = I.adicTopology) (hI : I.FG) [T2Space R] (ι : Type*) [Fintype ι] [DecidableEq ι]

local notation "Y" => adicRootTorus u ht hI ι
local notation "E" => integralExponent p ι
local notation "W" => (ι → Localization.Away (p : ℤ))
local notation "γ" => (fun i : ι ↦ ofAdd (Pi.single i (1 : ℤ_[p]) : ι → ℤ_[p]))

theorem rootProjector_factorization :
    ∃ D : ι → (Y ⟶ Y), ((u.q 0 : R) - 1) •
      (𝟙 (Y) - rootProjection u ht hI ι ≫ rootInclusion u ht hI ι) =
        ∑ i, (commAction (Y) (γ i) - 𝟙 (Y)) ≫ D i := by
  classical
  have h (m : W) : ∃ w : ι → R, ∑ i, w i * (u.weight ht hI m (γ i) - 1) =
      if m ∈ Set.range E then 0 else (u.q 0 : R) - 1 := by
    split
    · exact ⟨0, by simp⟩
    · rename_i hm
      obtain ⟨i, r, hr⟩ := u.exists_weight_sub_dvd ht hI m hm
      refine ⟨Pi.single i r, ?_⟩
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, mul_comm, ← hr]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
  choose w hw using h
  refine ⟨fun i ↦ rootDiagonal u ht hI ι (fun m ↦ w m i), ?_⟩
  ext x
  rw [sum_hom_apply]
  change ((u.q 0 : R) - 1) • (x - (rootInclusion u ht hI ι).hom
    ((rootProjection u ht hI ι).hom x)) =
    ∑ i, (rootDiagonal u ht hI ι (fun m ↦ w m i)).hom
      ((commAction (Y) (γ i)).hom x - x)
  erw [rootInclusion_apply, rootProjection_apply]
  simp only [rootDiagonal_apply, commAction_apply]
  change I.extendedIdealCompletion (AddMonoidAlgebra R W) at x
  change ((u.q 0 : R) - 1) • (x - I.extendedIdealCompletionMap (mapDomainAlgHom R R E)
    (completedRestriction I E (integralExponent_injective p ι) x)) =
    ∑ i, completedDiagonal I (fun m ↦ w m i) (u.completedAction ht hI (γ i) x - x)
  apply completedCoeff_ext I
  intro m
  simp only [map_sum, completedCoeff_completedDiagonal]
  simp only [map_smul, smul_eq_mul, map_sub,
    completedCoeff_rootAction, ← sub_one_mul, ← mul_assoc, ← Finset.sum_mul, hw]
  split
  · rename_i hm
    obtain ⟨z, rfl⟩ := hm
    rw [completedCoeff_mapDomain I E (integralExponent_injective p ι),
      completedCoeff_restriction, sub_self, mul_zero, zero_mul]
  · rename_i hm
    rw [completedCoeff_mapDomain_of_notMem I E hm, sub_zero]

end TopRep
