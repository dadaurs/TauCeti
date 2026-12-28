/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueFree
public import TauCeti.RingTheory.Prismatic.Gauge.GlueReindex
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensoring with the Breuil–Kisin line

We compute actual tensor products over the ordinary Rees ring. The
isomorphism with a shift sends a tensor of homogeneous elements to the
summand of the sum of their indices. In particular the free lines have
the additive tensor law and opposite shifts are inverse to one another.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open TensorProduct

attribute [local instance] Diagram.reesModule line.lineModule

variable {W : Type*} [CommRing W] {p : ℕ}

namespace Diagram

variable (D : Diagram W p) (s : ℤ)

/-- Tensoring by the line `O{ s }` over the Rees ring computes the s-th twist. -/
def tensorTwist :
    (line W p (-s)).Total ⊗[ReesRing W p] D.Total ≃ₗ[ReesRing W p] (D.twist s).Total :=
  TensorProduct.congr (line.free W p (-s)).symm (LinearEquiv.refl _ _) ≪≫ₗ
    TensorProduct.lid _ _ ≪≫ₗ (D.twistTotal s).symm

/-- The generator, in index −s, shifts a homogeneous class to its new index. -/
theorem tensorTwist_generator (i : ℤ) (x : (D.twist s).M i) :
    D.tensorTwist s (line.generator W p (-s) ⊗ₜ[ReesRing W p] D.incl (s + i) x) =
      (D.twist s).incl i x := by
  have h : (line.free W p (-s)).symm (line.generator W p (-s)) = 1 := by
    rw [LinearEquiv.symm_apply_eq, line.free_apply, one_smul]
  rw [tensorTwist, LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    h, LinearEquiv.refl_apply, TensorProduct.lid_tmul, one_smul,
    LinearEquiv.symm_apply_eq, twistTotal_incl]

end Diagram

namespace line

variable (W p) (s r : ℤ)

/-- Multiplication of the normalized generators identifies the tensor product
of two free lines with the line of the sum of the indices. -/
def tensor :
    (line W p s).Total ⊗[ReesRing W p] (line W p r).Total ≃ₗ[ReesRing W p]
      (line W p (s + r)).Total :=
  TensorProduct.congr (free W p s).symm (free W p r).symm ≪≫ₗ
    TensorProduct.lid _ _ ≪≫ₗ free W p (s + r)

/-- On homogeneous elements the scalar is the power of p coming from
cancelling the t and u factors. -/
theorem tensor_incl (i j : ℤ) (x y : W) :
    tensor W p s r ((line W p s).incl i x ⊗ₜ[ReesRing W p] (line W p r).incl j y) =
      (line W p (s + r)).incl (i + j)
        (x * y * (p : W) ^ ((s - i).toNat + (r - j).toNat - (s + r - (i + j)).toNat)) := by
  apply (free W p (s + r)).symm.injective
  rw [tensor, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul, free_symm_incl,
    free_symm_incl, free_symm_incl, smul_mul_assoc, mul_smul_comm, monomial_mul,
    show s - i + (r - j) = s + r - (i + j) by omega, smul_smul, smul_smul]

theorem tensor_generator :
    tensor W p s r (generator W p s ⊗ₜ[ReesRing W p] generator W p r) =
      generator W p (s + r) := by
  have h (i : ℤ) : (free W p i).symm (generator W p i) = 1 := by
    rw [LinearEquiv.symm_apply_eq, free_apply, one_smul]
  rw [tensor, LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    h, h, TensorProduct.lid_tmul, one_smul, free_apply, one_smul]

end line

end TauCeti.Prismatic.Gauge
