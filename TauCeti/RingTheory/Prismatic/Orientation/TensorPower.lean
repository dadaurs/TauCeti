/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Orientation.Cotangent
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PiTensorProduct

/-!
# Trivializing tensor powers of the conormal module

The tensor power of an orientation gives a frame for each nonnegative
twist over the quotient ring. Its transition is the corresponding power
of the ratio of generators.
-/

public noncomputable section

open scoped TensorProduct
open PiTensorProduct

namespace TauCeti.Prism.Orientation

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  {P : Prism p A} (d e : Orientation P) (n : ℕ)

/-- The tensor of `n` copies of the chosen generator modulo the square. -/
@[expose] def conormalPower : (⨂[A ⧸ P.ideal]^n) P.ideal.Cotangent :=
  tprod _ fun _ ↦ d.conormalGen

/-- Trivialization of the `n`-th tensor power of the conormal module. -/
@[expose] def conormalPowerEquiv :
    (A ⧸ P.ideal) ≃ₗ[A ⧸ P.ideal] (⨂[A ⧸ P.ideal]^n) P.ideal.Cotangent :=
  (constantBaseRingEquiv (Fin n) (A ⧸ P.ideal)).symm.toLinearEquiv.trans
    (PiTensorProduct.congr (fun _ ↦ d.conormalEquiv))

@[simp] theorem conormalPowerEquiv_one :
    d.conormalPowerEquiv n 1 = d.conormalPower n := by
  have h : (constantBaseRingEquiv (Fin n) (A ⧸ P.ideal)).symm 1 =
      tprod (A ⧸ P.ideal) (fun _ : Fin n ↦ (1 : A ⧸ P.ideal)) := by
    rw [AlgEquiv.symm_apply_eq, constantBaseRingEquiv_tprod, Finset.prod_const_one]
  rw [conormalPowerEquiv, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply, h,
    congr_tprod]
  simp only [conormalEquiv_one, conormalPower]

theorem conormalPowerEquiv_apply (x : A ⧸ P.ideal) :
    d.conormalPowerEquiv n x = x • d.conormalPower n := by
  rw [← conormalPowerEquiv_one, ← map_smul, smul_eq_mul, mul_one]

theorem ratio_smul_conormalPower :
    (algebraMap A (A ⧸ P.ideal) (d.ratio e)) ^ n • e.conormalPower n = d.conormalPower n := by
  let f : (Fin n → P.ideal.Cotangent) →ₘₗ[A ⧸ P.ideal] (⨂[A ⧸ P.ideal]^n) P.ideal.Cotangent :=
    tprod _
  have h := f.map_smul_univ (fun _ ↦ algebraMap A (A ⧸ P.ideal) (d.ratio e))
    (fun _ ↦ e.conormalGen)
  simpa only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    IsScalarTower.algebraMap_smul, ratio_smul_conormalGen, f, conormalPower] using h.symm

theorem conormalPowerEquiv_change (x : A ⧸ P.ideal) :
    d.conormalPowerEquiv n x =
      e.conormalPowerEquiv n (algebraMap A (A ⧸ P.ideal) (d.ratio e) ^ n * x) := by
  rw [conormalPowerEquiv_apply, conormalPowerEquiv_apply, mul_comm, mul_smul,
    ratio_smul_conormalPower]

end TauCeti.Prism.Orientation
