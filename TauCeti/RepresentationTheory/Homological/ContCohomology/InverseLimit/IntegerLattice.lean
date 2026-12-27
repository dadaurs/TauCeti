/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.IntegerLattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Scalars

/-!
# Integer lattice restriction on limits of discrete p-primary modules

For surjective towers the continuous cochain comparison passes to the
inverse limit. The statement applies to any limiting cone, in particular
to the categorical inverse limit with its limit topology.
-/

public section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits TopRep

variable (p : ℕ) [Fact p.Prime] (d : ℕ)

local notation "Γ" => Multiplicative (Fin d → ℤ_[p])

private theorem quasiIso_toPadic_discrete_int (M : TopRep.{0} ℤ Γ) [DiscreteTopology M.V]
    (hM : Continuous fun q : Γ × M.V ↦ M.ρ q.1 q.2) (hp : IsAddPGroup p M.V) :
    QuasiIso (restrictHomogeneous (toPadic p d) M) := by
  let := M.distribMulAction
  have : ContinuousSMul Γ M.V := ⟨hM⟩
  have e : ofDiscreteModule ℤ Γ M.V = M := by
    obtain @⟨V, hV, hZ, t, h₁, h₂, ρ⟩ := M
    have eh : hZ = AddCommGroup.toIntModule V := Subsingleton.elim _ _
    subst hZ
    rfl
  exact e ▸ quasiIso_toPadic p d M.V hp

variable {k : Type} [Ring k] [TopologicalSpace k]

theorem quasiIso_toPadic_discrete (M : TopRep.{0} k Γ) [DiscreteTopology M.V]
    (hM : Continuous fun q : Γ × M.V ↦ M.ρ q.1 q.2) (hp : IsAddPGroup p M.V) :
    QuasiIso (restrictHomogeneous (toPadic p d) M) := by
  rw [← quasiIso_restrictHomogeneous_scalars_iff]
  have : DiscreteTopology (restrictScalarsInt.obj M).V :=
    inferInstanceAs (DiscreteTopology M.V)
  refine quasiIso_toPadic_discrete_int p d _ ?_ hp
  apply hM.congr
  intro q
  exact (restrictScalarsInt_obj_ρ_apply M q.1 q.2).symm

theorem quasiIso_toPadic_of_surjective
    {X : ℕᵒᵖ ⥤ TopRep.{0} k Γ} {s : Cone X} (hs : IsLimit s)
    [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun q : Γ × (X.obj i).V ↦ (X.obj i).ρ q.1 q.2)
    (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
    (hp : ∀ i, IsAddPGroup p (X.obj i).V) :
    QuasiIso (restrictHomogeneous (toPadic p d) s.pt) :=
  ContinuousCohomology.quasiIso_restrictHomogeneous_of_surjective _ hs hX hπ
    fun i ↦ quasiIso_toPadic_discrete p d _ (hX i) (hp i)

end TauCeti.IntegerLattice
