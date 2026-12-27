/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicTorus
public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicOrbit

/-!
# Continuous action on the completed q-torus

The action is jointly continuous for every finitely generated defining
ideal containing p and q minus one. Check orbit continuity on Laurent
monomials before passing to the completion.
-/

public noncomputable section

namespace TopRep

open PadicInt AddMonoidAlgebra Multiplicative

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  [IsAdicComplete I R] [t : TopologicalSpace R] (ht : t = I.adicTopology)
  (hp : (p : R) ∈ I) {q : Rˣ} (hq : (q : R) - 1 ∈ I) (ι : Type*) [Fintype ι]

local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "Λ" => AddMonoidAlgebra R (ι → ℤ)
local notation "Ω" => I.extendedIdealCompletion Λ

/-- The representation of the p-adic lattice by coordinate dilations. -/
abbrev adicTorus :=
  adicAlgebraAction I ht (completedAdicTorusAction (ι := ι) ht hp hq)

theorem adicTorus_action (g : Γ) (x : Ω) :
    (adicTorus ht hp hq ι).ρ g x = completedAdicTorusAction ht hp hq g x := (rfl)

theorem continuous_adicTorus (hI : I.FG) :
    Continuous fun x : Γ × (adicTorus ht hp hq ι).V ↦ (adicTorus ht hp hq ι).ρ x.1 x.2 := by
  let _ := I.adicModuleTopology Ω
  have : IsTopologicalAddGroup Ω := by infer_instance
  have : ContinuousSMul R Ω := adic_smul I ht Ω
  refine continuous_completedAdicAction I ht (completedAdicTorusAction ht hp hq) hI fun a ↦ ?_
  simp_rw [completedAdicTorusAction_of]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | single m r =>
    have h (g : Γ) : I.extendedIdealToCompletionₐ Λ (adicTorusAction ht hp hq g (single m r)) =
        adicWeight ht hp hq m g • I.extendedIdealToCompletionₐ Λ (single m r) := by
      rw [adicTorusAction_single, ← map_smul, smul_single, smul_eq_mul]
    simp_rw [h]
    exact (adicWeight ht hp hq m).continuous.smul continuous_const

theorem adicTorus_coeff_single [DecidableEq ι] (i : ι) (x : Ω) (m : ι → ℤ) :
    completedCoeff I m ((adicTorus ht hp hq ι).ρ (ofAdd (Pi.single i 1)) x) =
      (↑(q ^ m i) : R) * completedCoeff I m x :=
  completedCoeff_adicTorusAction_single ht hp hq i x m

end TopRep
