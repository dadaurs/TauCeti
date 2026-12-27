/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicLattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageRestriction

/-!
# Principal décalage of continuous lattice cochains

Restriction to the integer lattice computes the principal décalage
of continuous cochains for inverse limits of discrete p-primary modules,
including complete adic representations.
-/

public section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits TopRep

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  {a : R}

local notation "Γ" => Multiplicative (Fin d → ℤ_[p])

theorem quasiIso_restrictDecalage_of_isLimit
    {X : ℕᵒᵖ ⥤ TopRep.{0} R Γ} {s : Cone X} (hs : IsLimit s)
    [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun q : Γ × (X.obj i).V ↦ (X.obj i).ρ q.1 q.2)
    (hp : ∀ i, IsAddPGroup p (X.obj i).V) (ha : IsSMulRegular s.pt.V a) :
    QuasiIso (restrictDecalage (toPadic p d) s.pt (continuous_ρ_of_isLimit hs hX) ha) :=
  quasiIso_restrictDecalage _ _ _ ha
    (quasiIso_restrictDiscreteSource_of_isLimit p d hs hX hp)

theorem quasiIso_restrictDecalage_adic (I : Ideal R) (hp : (p : R) ∈ I.radical)
    (M : TopRep.{0} R Γ) [IsAdicComplete I M.V] (ht : M.hV3 = I.adicModuleTopology M.V)
    (hM : Continuous fun q : Γ × M.V ↦ M.ρ q.1 q.2) (ha : IsSMulRegular M.V a) :
    QuasiIso (restrictDecalage (toPadic p d) M hM ha) :=
  quasiIso_restrictDecalage _ _ _ ha
    (quasiIso_restrictDiscreteSource_adic p d I hp M ht hM)

end TauCeti.IntegerLattice
