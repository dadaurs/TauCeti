/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicRootFactorization
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageRetraction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicTorusComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Continuous q-de Rham comparison for the completed tower of Laurent roots

A finite decomposition by coordinate differences kills the fractional projector
on continuous cohomology after multiplication by q₀ − 1. Thus décalage retains
the completed integral Laurent algebra. The comparison projects onto integral
monomials and then evaluates alternatingly in the coordinate directions.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory TopRep Multiplicative AddMonoidAlgebra PadicInt QTorus

variable {R : Type} [CommRing R] [t : TopologicalSpace R]

theorem commAction_map {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (A : TopRep.{0} R G) (z : G) (n : ℕ) :
    (continuousCohomologyFunctor R G n).map (commAction A z) =
      𝟙 _ := by
  rw [continuousCohomologyFunctor_map]
  exact ContinuousCohomology.map_eq_id_of_inner z (ContinuousMonoidHom.id G)
    (fun g ↦ by simp [mul_comm]) (commAction A z) (commAction_apply A z) n

variable {p : ℕ} [Fact p.Prime] (d : ℕ) {I : Ideal R} [IsAdicComplete I R]
  (u : AdicRoots p I) (ht : t = I.adicTopology) (hI : I.FG) [T2Space R]
  (hr : IsRegular ((u.q 0 : R) - 1))

local notation "Γ" => Multiplicative (Fin d → ℤ_[p])
local notation "X" => adicTorus ht u.prime_mem u.sub_mem (Fin d)
local notation "Y" => adicRootTorus u ht hI (Fin d)
local notation "hX" => continuous_adicTorus ht u.prime_mem u.sub_mem (Fin d) hI
local notation "hY" => continuous_adicRootTorus u ht hI (Fin d)
local notation "j" => rootInclusion u ht hI (Fin d)
local notation "π" => rootProjection u ht hI (Fin d)
local notation "μ" => ((u.q 0 : R) - 1)

theorem scaled_rootProjector_map (n : ℕ) :
    μ • (continuousCohomologyFunctor R Γ n).map ((π) ≫ (j)) =
      μ • 𝟙 (continuousCohomology n (Y)) := by
  obtain ⟨D, hD⟩ := rootProjector_factorization u ht hI (Fin d)
  have h := congrArg (continuousCohomologyFunctor R Γ n).map hD
  rw [Functor.map_smul, Functor.map_sub, CategoryTheory.Functor.map_id, smul_sub,
    Functor.map_sum] at h
  simp only [Functor.map_comp, Functor.map_sub, commAction_map, CategoryTheory.Functor.map_id,
    sub_self, Limits.zero_comp, Finset.sum_const_zero] at h
  rw [Functor.map_comp]
  exact (sub_eq_zero.mp h).symm

include hr in
theorem adicRootTorus_regular : IsSMulRegular (Y).V μ :=
  isSMulRegular_completed I hr.left

local notation "rX" => adicTorus_regular d ht u.prime_mem u.sub_mem hr
local notation "rY" => adicRootTorus_regular d u ht hI hr

theorem quasiIso_rootRetraction :
    QuasiIso (continuousDecalageMap (hX) (hY) (rX) (rY) (j)) ∧
    QuasiIso (continuousDecalageMap (hY) (hX) (rY) (rX) (π)) :=
  quasiIso_continuousDecalageMap_of_scaled_inverse (hX) (hY) (rX) (rY) (j) (π)
    (fun n ↦ by
      rw [rootInclusion_projection, CategoryTheory.Functor.map_id]
      rfl)
    (scaled_rootProjector_map d u ht hI)

/-- Explicit comparison from the full completed root tower to integral q-forms. -/
def adicRootComparison : continuousDecalage (hY) (rY) ⟶ completedLogComplex I (u.q 0) (Fin d) :=
  continuousDecalageMap (hY) (hX) (rY) (rX) (π) ≫
    adicTorusComparison d ht u.prime_mem u.sub_mem hI hr

theorem quasiIso_adicRootComparison : QuasiIso (adicRootComparison d u ht hI hr) := by
  have := (quasiIso_rootRetraction d u ht hI hr).2
  have := quasiIso_adicTorusComparison d ht u.prime_mem u.sub_mem hI hr
  unfold adicRootComparison
  infer_instance

end TauCeti.IntegerLattice
