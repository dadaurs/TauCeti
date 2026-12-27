/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Dense
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Torsion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic

/-!
# Restriction with discrete p-primary coefficients by dimension shifting

For a dense homomorphism to a compact group, it suffices to show that
restriction preserves acyclicity of modules coinduced from the identity.
The shifted module remains p-primary without a uniform exponent bound.
-/

public section

namespace TauCeti.ContCohomology

open CategoryTheory TopRep HomologicalComplex

variable {p : ℕ} {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] (φ : H →ₜ* G) (hφ : DenseRange φ)
  (hco : ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A], IsAddPGroup p A → ∀ n : ℕ,
      Subsingleton (continuousCohomology (n + 1)
        (res (φ : H →* G) (ofDiscreteModule ℤ G (DiscreteCoind G ⊥ A)))))
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] (hp : IsAddPGroup p M)

include hφ hco hp in
theorem quasiIso_restrictHomogeneous_of_coind :
    QuasiIso (restrictHomogeneous φ (ofDiscreteModule ℤ G M)) := by
  rw [quasiIso_iff]
  intro n
  induction n generalizing M with
  | zero =>
    exact quasiIsoAt_restrictHomogeneous_zero φ _ hφ
      (continuous_ofDiscreteModule_ρ (R := ℤ) G M)
  | succ n ih =>
    let B := ofDiscreteModule ℤ G (DiscreteCoind G ⊥ M)
    have hB (j : ℕ) := (exactAt_forget_homogeneous_iff B (j + 1)).mpr
      (subsingleton_continuousCohomology_discreteCoind_bot_int G M j)
    have hB' (j : ℕ) := (exactAt_forget_homogeneous_iff (res (φ : H →* G) B) (j + 1)).mpr
      (hco M hp j)
    have hm : Epi (homologyMap (restrictHomogeneous φ B) n) := by
      cases n with
      | zero =>
        have h0 := quasiIsoAt_restrictHomogeneous_zero φ B hφ
          (continuous_ofDiscreteModule_ρ (R := ℤ) G (DiscreteCoind G ⊥ M))
        rw [quasiIsoAt_iff_isIso_homologyMap] at h0
        infer_instance
      | succ j => exact (hB' j).isZero_homology.epi _
    exact quasiIsoAt_restrictHomogeneous_succ φ (coindShortExact G ⊥ M).topShortExact n
      (hB n) (hB' n) hm (ih _ (isAddPGroup_coindQuotient G ⊥ M hp))

end TauCeti.ContCohomology
