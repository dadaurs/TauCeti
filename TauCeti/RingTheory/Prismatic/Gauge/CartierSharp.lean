/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Units
public import Mathlib.RingTheory.WittVector.Identities

/-!
# Scalar action on the kernel of Witt Frobenius

For the left column of Bhatt's diagram (3.3.2), the Witt-module
of points of the divided power additive group is the kernel of
Witt Frobenius. Its scalar action factors through the zeroth component.
-/

@[expose] public noncomputable section

namespace TauCeti.Prismatic.WCart

open WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

local notation "A" => WittVector p R

/-- Points of the divided power additive group, as an ideal in the Witt ring. -/
abbrev sharp (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Ideal (WittVector p R) :=
  RingHom.ker WittVector.frobenius

namespace sharp

/-- Verschiebung annihilates the Frobenius kernel by the projection formula. -/
theorem verschiebung_mul (x : A) (y : sharp p R) : verschiebung x * y.val = 0 := by
  have hy : WittVector.frobenius y.val = 0 := y.property
  rw [← verschiebung_mul_frobenius, hy, mul_zero, map_zero]

/-- The Witt-module action on this kernel depends only on the residue. -/
theorem smul_eq_teichmuller (x : A) (y : sharp p R) :
    x • y = teichmuller p (x.coeff 0) • y := by
  apply Subtype.ext
  change x * y.val = teichmuller p (x.coeff 0) * y.val
  nth_rw 1 [eq_teichmuller_add_verschiebung_shift x]
  rw [add_mul, verschiebung_mul, add_zero]

/-- Scalar action of the base on the divided power additive group. -/
def action (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    R →+* Module.End (WittVector p R) (sharp p R) where
  toFun r := teichmuller p r • LinearMap.id
  map_one' := by rw [map_one, one_smul]; rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro y
    change teichmuller p (a * b) • y = teichmuller p a • teichmuller p b • y
    rw [map_mul, mul_smul]
  map_zero' := by rw [teichmuller_zero, zero_smul]
  map_add' a b := by
    apply LinearMap.ext
    intro y
    change teichmuller p (a + b) • y = teichmuller p a • y + teichmuller p b • y
    rw [← add_smul, smul_eq_teichmuller (teichmuller p a + _), add_coeff_zero,
      teichmuller_coeff_zero, teichmuller_coeff_zero]

@[simp]
theorem action_apply (a : R) (y : sharp p R) :
    action p R a y = teichmuller p a • y := rfl

/-- The product relation on the Rees chart also holds on the Frobenius kernel. -/
theorem chart_relation {u t : R} (h : t * u = p) (y : sharp p R) :
    teichmuller p t • teichmuller p u • y = (p : A) • y := by
  rw [← mul_smul, ← map_mul, h, smul_eq_teichmuller (p : A),
    ← constantCoeff_apply, map_natCast (WittVector.constantCoeff (p := p))]

end sharp

end TauCeti.Prismatic.WCart
