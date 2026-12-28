/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Ring

/-!
# The multiplicative group on the affine gauge chart

A unit acts on every algebra-valued point by opposite scalings of t and u.
The action commutes with change of test algebra. On each principal open
the corresponding coordinate identifies the points with units, so the
action is simply transitive there.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

variable {W A B : Type*} [CommRing W] [CommRing A] [CommRing B] [Algebra W A] [Algebra W B]
  {p : ℕ}

section Action

variable (a b : Aˣ) (x : ReesRing W p →ₐ[W] A)

/-- Change of trivialization by a unit of the test algebra. -/
def rescale : ReesRing W p →ₐ[W] A :=
  lift p (a.val * x (t W p)) ((a⁻¹).val * x (u W p)) (by
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul, ← map_mul, t_mul_u, map_natCast])

@[simp]
theorem rescale_t : rescale a x (t W p) = a.val * x (t W p) :=
  lift_t _ _ _ _

@[simp]
theorem rescale_u : rescale a x (u W p) = (a⁻¹).val * x (u W p) :=
  lift_u _ _ _ _

@[simp]
theorem rescale_one : rescale 1 x = x :=
  hom_ext (by simp) (by simp)

theorem rescale_mul : rescale (a * b) x = rescale a (rescale b x) := by
  apply hom_ext
  · simp [mul_assoc]
  · simp [mul_left_comm, mul_assoc]

/-- Rescaling commutes with extension of the test algebra. -/
theorem comp_rescale (g : A →ₐ[W] B) :
    g.comp (rescale a x) = rescale (Units.map g.toMonoidHom a) (g.comp x) := by
  apply hom_ext
  · simp
  · simp [← map_inv]

/-- The action by a fixed unit is an equivalence of points. -/
def rescaleEquiv (W : Type*) [CommRing W] [Algebra W A] (p : ℕ) :
    (ReesRing W p →ₐ[W] A) ≃ (ReesRing W p →ₐ[W] A) where
  toFun := rescale a
  invFun := rescale a⁻¹
  left_inv x := by rw [← rescale_mul, inv_mul_cancel, rescale_one]
  right_inv x := by rw [← rescale_mul, mul_inv_cancel, rescale_one]

end Action

/-- A point with invertible t is determined by its t-coordinate. -/
theorem point_ext_t {x y : ReesRing W p →ₐ[W] A} (h : IsUnit (x (t W p)))
    (e : x (t W p) = y (t W p)) : x = y := by
  apply hom_ext e
  apply h.mul_left_cancel
  conv_rhs => lhs; rw [e]
  rw [← map_mul, ← map_mul, t_mul_u, map_natCast, map_natCast]

/-- A point with invertible u is determined by its u-coordinate. -/
theorem point_ext_u {x y : ReesRing W p →ₐ[W] A} (h : IsUnit (x (u W p)))
    (e : x (u W p) = y (u W p)) : x = y := by
  refine hom_ext ?_ e
  apply h.mul_left_cancel
  conv_rhs => lhs; rw [e]
  rw [← map_mul, ← map_mul, u_mul_t, map_natCast, map_natCast]

theorem existsUnique_rescale_t (x y : ReesRing W p →ₐ[W] A)
    (hx : IsUnit (x (t W p))) (hy : IsUnit (y (t W p))) :
    ∃! a : Aˣ, rescale a x = y := by
  let a := hy.unit * hx.unit⁻¹
  have h : rescale a x (t W p) = y (t W p) := by
    rw [rescale_t]
    exact congrArg Units.val (inv_mul_cancel_right hy.unit hx.unit)
  refine ⟨a, point_ext_t (h.symm ▸ hy) h, fun b hb ↦ Units.ext ?_⟩
  apply hx.mul_right_cancel
  rw [← rescale_t, ← rescale_t, hb, h]

theorem existsUnique_rescale_u (x y : ReesRing W p →ₐ[W] A)
    (hx : IsUnit (x (u W p))) (hy : IsUnit (y (u W p))) :
    ∃! a : Aˣ, rescale a x = y := by
  let a := (hy.unit * hx.unit⁻¹)⁻¹
  have h : rescale a x (u W p) = y (u W p) := by
    rw [rescale_u, show a⁻¹ = hy.unit * hx.unit⁻¹ from inv_inv _]
    exact congrArg Units.val (inv_mul_cancel_right hy.unit hx.unit)
  refine ⟨a, point_ext_u (h.symm ▸ hy) h, fun b hb ↦ inv_injective (Units.ext ?_)⟩
  apply hx.mul_right_cancel
  rw [← rescale_u, ← rescale_u, hb, h]

end TauCeti.Prismatic.Gauge
