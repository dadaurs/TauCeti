/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicRestriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.RestrictionQuasiIso

/-!
# Continuous to ordinary cohomology for a p-adic lattice

In inhomogeneous coordinates the integer lattice comparison of BMS1,
Lemma 7.3, is evaluation on integer tuples. This computes the underlying
module of Mathlib's continuous cohomology by ordinary group cohomology.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits TopRep HomologicalComplex

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {k : Type} [CommRing k] [TopologicalSpace k]
  {X : ℕᵒᵖ ⥤ TopRep.{0} k (Multiplicative (Fin d → ℤ_[p]))}
  {s : Cone X} (hs : IsLimit s)
  [∀ i, DiscreteTopology (X.obj i).V]
  (hX : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (X.obj i).V ↦
    (X.obj i).ρ q.1 q.2)
  (hp : ∀ i, IsAddPGroup p (X.obj i).V)

local notation "hM" => continuous_ρ_of_isLimit hs hX

include hp in
theorem quasiIso_restrictDiscreteSource_of_isLimit :
    QuasiIso (restrictDiscreteSource (toPadic p d) s.pt (hM)) :=
  (quasiIso_restrictDiscreteSource_iff _ _ _).mpr
    (quasiIso_toPadic_of_isLimit p d hs hX hp)

/-- The underlying module of continuous cohomology is ordinary group
cohomology of the integer lattice, via the actual restriction of cochains. -/
def continuousToOrdinary (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n s.pt) ≅
      groupCohomology (discreteRestrictionRep (toPadic p d) s.pt) n := by
  have := quasiIso_restrictDiscreteSource_of_isLimit p d hs hX hp
  exact (continuousInhomogeneousCochainsHomologyIso s.pt (hM) n).symm ≪≫
    isoOfQuasiIsoAt (restrictDiscreteSource (toPadic p d) s.pt (hM)) n

theorem continuousToOrdinary_hom (n : ℕ) :
    (continuousInhomogeneousCochainsHomologyIso s.pt (hM) n).hom ≫
        (continuousToOrdinary p d hs hX hp n).hom =
      homologyMap (restrictDiscreteSource (toPadic p d) s.pt (hM)) n := by
  simp [continuousToOrdinary]

end TauCeti.IntegerLattice
