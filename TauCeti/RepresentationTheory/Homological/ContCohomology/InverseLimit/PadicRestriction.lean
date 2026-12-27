/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.IntegerLattice
public import TauCeti.RepresentationTheory.Continuous.TopRep.ProjectionRange

/-!
# Restriction from the p-adic lattice with inverse limit coefficients

For a tower of discrete p-primary representations with continuous actions,
restriction of homogeneous cochains to the integer lattice is a
quasi-isomorphism (BMS1, Lemma 7.3). No surjectivity of the transitions is
required. Replacing the stages by the images of the limit projections
retains the limit topology and gives a tower with surjective transitions.
-/

public section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits TopRep HomologicalComplex

variable (p : ℕ) [Fact p.Prime] (d : ℕ)

local notation "Γ" => Multiplicative (Fin d → ℤ_[p])
local notation "L" => Multiplicative (Fin d → ℤ)

variable {k : Type} [Ring k] [TopologicalSpace k]
  {X : ℕᵒᵖ ⥤ TopRep.{0} k (Multiplicative (Fin d → ℤ_[p]))} {s : Cone X} (hs : IsLimit s)
  [∀ i, DiscreteTopology (X.obj i).V]
  (hX : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (X.obj i).V ↦
    (X.obj i).ρ q.1 q.2)
  (hp : ∀ i, IsAddPGroup p (X.obj i).V)

include hs hX hp in
theorem quasiIso_toPadic_of_isLimit :
    QuasiIso (restrictHomogeneous (toPadic p d) s.pt) := by
  have : ∀ i, DiscreteTopology ((ProjectionRange.diagram s).obj i).V :=
    fun i ↦ ProjectionRange.discrete s i
  refine quasiIso_toPadic_of_surjective p d (s := ProjectionRange.cone s)
    (ProjectionRange.isLimit s hs)
    (fun i ↦ ProjectionRange.continuous_action s i (hX i))
    (fun i ↦ ProjectionRange.map_surjective s _) ?_
  intro i x
  obtain ⟨n, hn⟩ := hp i x.val
  exact ⟨n, Subtype.ext hn⟩

include hs hX hp in
theorem isIso_resMap_toPadic (n : ℕ) :
    IsIso ((forget₂ (TopModuleCat k) (ModuleCat k)).map
      (_root_.ContinuousCohomology.resMap (toPadic p d)
        (𝟙 (res (toPadic p d : (L) →* Γ) s.pt)) n)) :=
  (quasiIsoAt_restrictHomogeneous_iff _ _ n).mp
    ((quasiIso_iff _).mp (quasiIso_toPadic_of_isLimit p d hs hX hp) n)

include hs hX in
theorem quasiIso_toPadic_of_killed
    (hk : ∀ i : ℕ, ∀ x : (X.obj (.op i)).V, p ^ i • x = 0) :
    QuasiIso (restrictHomogeneous (toPadic p d) s.pt) :=
  quasiIso_toPadic_of_isLimit p d hs hX (fun i x ↦ ⟨i.unop, hk i.unop x⟩)

end TauCeti.IntegerLattice
