/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueHom
public import TauCeti.RingTheory.Prismatic.Gauge.GlueRankOne

/-!
# The gluing test for morphisms of gauge lines

The images on both ends of a map of lines are determined by the value on
the source generator. Consequently the square of semilinear equivalences
commutes exactly when this value solves the difference equation for the
quotient unit, with the difference of the two weights.
-/

public section

namespace TauCeti.Prismatic.Gauge.line

variable {W : Type*} [CommRing W] {p : ℕ} {s r : ℤ} (σ : W ≃+* W) (a b : Wˣ)
  (f : Diagram.Hom (line W p s) (line W p r))

local notation "G" => gluing p s σ a
local notation "H" => gluing p r σ b

private theorem linear_apply (f : W →ₗ[W] W) (x : W) : f x = x * f 1 := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem mapT_one :
    f.mapT (G).tEnd (H).tEnd 1 = (p : W) ^ (s - r).toNat * f.map s 1 := by
  have h := f.mapT_ι (G).tEnd (H).tEnd s 1
  rwa [gluing_tEnd_ι, gluing_tEnd_ι, sub_self, Int.toNat_zero, pow_zero, one_mul] at h

theorem mapU_one :
    f.mapU (G).uEnd (H).uEnd 1 = (p : W) ^ (r - s).toNat * f.map s 1 := by
  have h := f.mapU_ι (G).uEnd (H).uEnd s 1
  rwa [gluing_uEnd_ι, gluing_uEnd_ι, sub_self, Int.toNat_zero, pow_zero, one_mul] at h

theorem respects_iff_one :
    f.Respects G H ↔ f.mapT (G).tEnd (H).tEnd ((G).τ 1) =
      (H).τ (f.mapU (G).uEnd (H).uEnd 1) := by
  refine ⟨fun h ↦ h 1, fun h x ↦ ?_⟩
  rw [gluing_apply, map_one, mul_one, gluing_apply] at h
  rw [gluing_apply, gluing_apply, linear_apply (f.mapU _ _) x, map_mul σ, mul_comm (a.val),
    ← smul_eq_mul, map_smul, smul_eq_mul, h, mul_left_comm]

theorem respects_iff :
    f.Respects G H ↔ (gluing p r σ (a⁻¹ * b)).difference s (f.map s 1) = 0 := by
  rw [respects_iff_one, gluing_apply, map_one, mul_one, linear_apply (f.mapT _ _) a.val,
    mapT_one, gluing_apply, mapU_one, map_mul, map_pow, map_natCast, difference_apply,
    sub_eq_zero, Units.val_mul]
  conv_rhs => rw [← a.isUnit.mul_right_inj]
  simp only [mul_left_comm (a.val) ((p : W) ^ (r - s).toNat), ← mul_assoc (a.val)
    ((a⁻¹).val * b.val), ← mul_assoc (a.val) ((a⁻¹).val), Units.mul_inv, one_mul]
  rw [mul_left_comm b.val]

end TauCeti.Prismatic.Gauge.line
