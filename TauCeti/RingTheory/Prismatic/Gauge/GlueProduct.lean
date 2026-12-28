/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueRankOne
public import TauCeti.RingTheory.Prismatic.Gauge.GlueTensor

/-!
# Frobenius compatibility of the tensor law on lines

Both specializations of the graded tensor pairing are the ordinary
multiplication pairing. Under these identifications the tensor product
of the two Frobenius gluings is the gluing by the product unit.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.line

open TensorProduct

attribute [local instance] lineModule RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {W : Type*} [CommRing W] (p : ℕ) (s r : ℤ)

/-- Coefficient of the product in the normalized basis at index i+j. -/
def product (i j : ℤ) (x y : W) : W :=
  x * y * (p : W) ^ ((s - i).toNat + (r - j).toNat - (s + r - (i + j)).toNat)

theorem tensor_homogeneous (i j : ℤ) (x y : W) :
    tensor W p s r ((line W p s).incl i x ⊗ₜ[ReesRing W p] (line W p r).incl j y) =
      (line W p (s + r)).incl (i + j) (product p s r i j x y) :=
  tensor_incl W p s r i j x y

theorem tEnd_product (i j : ℤ) (x y : W) :
    (tEnd W p (s + r)).ι (i + j) (product p s r i j x y) =
      (tEnd W p s).ι i x * (tEnd W p r).ι j y := by
  rw [tEnd_ι, tEnd_ι, tEnd_ι, product, mul_comm (x * y), ← mul_assoc, ← pow_add,
    mul_mul_mul_comm ((p : W) ^ (i - s).toNat) x _ y, ← pow_add]
  congr 2
  omega

theorem uEnd_product (i j : ℤ) (x y : W) :
    (uEnd W p (s + r)).ι (i + j) (product p s r i j x y) =
      (uEnd W p s).ι i x * (uEnd W p r).ι j y := by
  rw [uEnd_ι, uEnd_ι, uEnd_ι, product, mul_comm (x * y), ← mul_assoc, ← pow_add,
    mul_mul_mul_comm ((p : W) ^ (s - i).toNat) x _ y, ← pow_add]
  congr 2
  omega

variable (σ : W ≃+* W) (a b : Wˣ)

/-- The tensor product of the two semilinear equivalences corresponds to
the product gluing under the canonical identifications of the ends. -/
theorem gluing_tensor (z : W ⊗[W] W) :
    (gluing p (s + r) σ (a * b)).τ (TensorProduct.lid W W z) =
      TensorProduct.lid W W
        (TensorProduct.congr (gluing p s σ a).τ (gluing p r σ b).τ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [TensorProduct.lid_tmul, smul_eq_mul, TensorProduct.congr_tmul,
      TensorProduct.lid_tmul, smul_eq_mul, gluing_apply, gluing_apply, gluing_apply,
      map_mul, Units.val_mul, mul_mul_mul_comm]

theorem dividedFrobenius_product (i j : ℤ) (x y : W) :
    (gluing p (s + r) σ (a * b)).dividedFrobenius (i + j) (product p s r i j x y) =
      (gluing p s σ a).dividedFrobenius i x * (gluing p r σ b).dividedFrobenius j y := by
  have h := gluing_tensor p s r σ a b ((uEnd W p s).ι i x ⊗ₜ[W] (uEnd W p r).ι j y)
  rw [TensorProduct.lid_tmul, smul_eq_mul, ← uEnd_product,
    TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul] at h
  rw [Diagram.Gluing.dividedFrobenius_apply, Diagram.Gluing.dividedFrobenius_apply,
    Diagram.Gluing.dividedFrobenius_apply, gluing_uEnd_ι, gluing_uEnd_ι, gluing_uEnd_ι]
  rwa [uEnd_ι, uEnd_ι, uEnd_ι] at h

end TauCeti.Prismatic.Gauge.line
