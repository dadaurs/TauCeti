/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis

import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Reduction of a topological basis along an open ideal

An I-adic basis becomes an ordinary basis on tensoring with the quotient
by any ideal containing a power of I. The index set may be infinite. This
gives faithful flatness of all finite-level reductions of completed root
algebras with a nonempty topological basis.
-/

public noncomputable section

namespace TauCeti.AdicBasis

open TensorProduct Submodule

variable {A M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  {I J : Ideal A} (c : AdicBasis ι I M)

local notation "R" => A ⧸ J
local notation "T" => R ⊗[A] M
local notation "b" => fun i ↦ (1 : R) ⊗ₜ[A] c.b i

/-- The coordinate maps descend to the reduction. -/
def residueCoord (J : Ideal A) (i : ι) : (A ⧸ J) ⊗[A] M →ₗ[A ⧸ J] A ⧸ J :=
  (J.mkQ.comp (c.coord i)).liftBaseChange (A ⧸ J)

@[simp]
theorem residueCoord_one_tmul (i : ι) (x : M) :
    c.residueCoord J i (1 ⊗ₜ[A] x) = Ideal.Quotient.mk J (c.coord i x) := by
  rw [residueCoord, LinearMap.liftBaseChange_one_tmul]
  rfl

/-- Independence is preserved even for ideals that are not open. -/
theorem linearIndependent_one_tmul (J : Ideal A) :
    LinearIndependent (A ⧸ J) (fun i ↦ (1 : A ⧸ J) ⊗ₜ[A] c.b i) := by
  refine .of_pairwise_dual_eq_zero_one _ (c.residueCoord J) ?_ ?_
  · intro i j h
    rw [residueCoord_one_tmul, c.coord_b_ne h, map_zero]
  · intro i
    rw [residueCoord_one_tmul, c.coord_b_self, map_one]

variable {n : ℕ} (h : I ^ n ≤ J)

include h in
/-- Density gives actual spanning when the reduction ideal is open. -/
theorem span_one_tmul : span R (Set.range (b)) = ⊤ := by
  let V := span R (Set.range (b))
  let P := (V.restrictScalars A).comap (TensorProduct.mk A R M 1)
  have hP : I ^ n • (⊤ : Submodule A M) ≤ P := by
    refine smul_le.mpr fun a ha x _ ↦ ?_
    change (1 : R) ⊗ₜ[A] (a • x) ∈ V
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (h ha), zero_mul, zero_tmul]
    exact zero_mem _
  refine top_unique fun y _ ↦ ?_
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (quotTensorEquivQuotSMul M J y)
  have he : (1 : R) ⊗ₜ[A] x = y := by
    rw [← quotTensorEquivQuotSMul_symm_mk, hx, LinearEquiv.symm_apply_apply]
  rw [← he]
  have hv : x ∈ P := c.mem_of_coord hP fun i ↦
    P.smul_mem _ (show (b) i ∈ V from subset_span ⟨i, rfl⟩)
  exact hv

/-- The residue basis on any open quotient. -/
def residueBasis : Module.Basis ι R T :=
  Module.Basis.mk (c.linearIndependent_one_tmul J) (c.span_one_tmul h).ge

@[simp]
theorem residueBasis_apply (i : ι) : c.residueBasis h i = (1 : R) ⊗ₜ[A] c.b i :=
  Module.Basis.mk_apply _ _ _

include c h in
/-- Nonempty topologically free modules are faithfully flat on every open reduction. -/
theorem faithfullyFlat_residue [Nonempty ι] : Module.FaithfullyFlat R T :=
  Module.FaithfullyFlat.of_linearEquiv _ _ (c.residueBasis h).repr

end TauCeti.AdicBasis
