/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicLimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.LatticeComparison

/-!
# Integer lattice comparison for complete adic modules

For an ideal containing some power of p, a complete adic module with
continuous action of a finite rank p-adic lattice satisfies the integer
lattice comparison. The coefficient ring and module need not be finite.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory TopRep HomologicalComplex

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  (I : Ideal R) (hp : (p : R) ∈ I.radical)
  (M : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))) [IsAdicComplete I M.V]
  (ht : M.hV3 = I.adicModuleTopology M.V)
  (hM : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × M.V ↦ M.ρ q.1 q.2)

include ht hp hM in
theorem quasiIso_toPadic_adic :
    QuasiIso (restrictHomogeneous (toPadic p d) M) := by
  have : ∀ i, DiscreteTopology ((AdicQuotient.diagram I M ht).obj i).V :=
    fun i ↦ AdicQuotient.discrete I M ht i.unop
  refine quasiIso_toPadic_of_isLimit p d (s := AdicQuotient.cone I M ht)
    (AdicQuotient.isLimit I M ht)
    (fun i ↦ AdicQuotient.continuous_action I M ht hM i.unop) ?_
  obtain ⟨e, he⟩ := hp
  exact fun i x ↦ ⟨e * i.unop, AdicQuotient.killed I M he i.unop x⟩

include ht hp in
theorem quasiIso_restrictDiscreteSource_adic :
    QuasiIso (restrictDiscreteSource (toPadic p d) M hM) :=
  (quasiIso_restrictDiscreteSource_iff _ _ _).mpr
    (quasiIso_toPadic_adic p d I hp M ht hM)

/-- Continuous cohomology of an adically complete representation by restriction. -/
def adicContinuousToOrdinary (n : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology n M) ≅
      groupCohomology (discreteRestrictionRep (toPadic p d) M) n := by
  have := quasiIso_restrictDiscreteSource_adic p d I hp M ht hM
  exact (continuousInhomogeneousCochainsHomologyIso M hM n).symm ≪≫
    isoOfQuasiIsoAt (restrictDiscreteSource (toPadic p d) M hM) n

theorem adicContinuousToOrdinary_hom (n : ℕ) :
    (continuousInhomogeneousCochainsHomologyIso M hM n).hom ≫
        (adicContinuousToOrdinary p d I hp M ht hM n).hom =
      homologyMap (restrictDiscreteSource (toPadic p d) M hM) n := by
  simp [adicContinuousToOrdinary]

end TauCeti.IntegerLattice
