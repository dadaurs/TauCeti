/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The algebra of the two gauge coordinates

The algebraic chart of Bhatt, Prismatic F-gauges, Construction 3.3.1,
over an arbitrary commutative base. The variable `t` has degree one and
`u` has degree minus one. The relation imposes no regularity hypothesis
on the base, so this presentation also applies on the special fibre.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open MvPolynomial

variable (W : Type*) [CommRing W] (p : ℕ)

/-- The equation of the two-coordinate chart. -/
def relation : MvPolynomial Bool W :=
  X false * X true - (p : MvPolynomial Bool W)

/-- The presented algebra `W[t,u]/(tu-p)`. -/
abbrev ReesRing := MvPolynomial Bool W ⧸ Ideal.span {relation W p}

/-- Coordinate of degree one, lowering the filtration index. -/
def t : ReesRing W p :=
  Ideal.Quotient.mk _ (X false)

/-- Coordinate of degree minus one, raising the filtration index. -/
def u : ReesRing W p :=
  Ideal.Quotient.mk _ (X true)

theorem mk_X_false :
    Ideal.Quotient.mk (Ideal.span {relation W p}) (X false) = t W p := by rfl

theorem mk_X_true :
    Ideal.Quotient.mk (Ideal.span {relation W p}) (X true) = u W p := by rfl

@[simp]
theorem t_mul_u : t W p * u W p = p := by
  rw [t, u, ← map_mul, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton_self (relation W p)

@[simp]
theorem u_mul_t : u W p * t W p = p := by
  rw [mul_comm, t_mul_u]

variable {W p}

/-- A morphism of algebras out of the chart is determined by the two coordinates. -/
@[ext]
theorem hom_ext {A : Type*} [Semiring A] [Algebra W A]
    {f g : ReesRing W p →ₐ[W] A}
    (ht : f (t W p) = g (t W p)) (hu : f (u W p) = g (u W p)) : f = g := by
  apply Ideal.Quotient.algHom_ext W
  apply MvPolynomial.algHom_ext
  rintro (_ | _)
  · exact ht
  · exact hu

variable {A : Type*} [CommRing A] [Algebra W A] (p : ℕ)

/-- The classifying map of a factorization of `p` in a commutative algebra. -/
def lift (x y : A) (h : x * y = p) : ReesRing W p →ₐ[W] A :=
  Ideal.Quotient.liftₐ _ (aeval (R := W) (fun b : Bool ↦ if b then y else x)) (by
    intro a ha
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [relation, h])

variable (x y : A) (h : x * y = p)

@[simp]
theorem lift_t : lift p x y h (t W p) = x := by
  change aeval (R := W) (fun b : Bool ↦ if b then y else x) (X false) = x
  simp

@[simp]
theorem lift_u : lift p x y h (u W p) = y := by
  change aeval (R := W) (fun b : Bool ↦ if b then y else x) (X true) = y
  simp

/-- Algebra-valued points of the chart are factorizations of `p`. -/
def pointsEquiv : (ReesRing W p →ₐ[W] A) ≃ {z : A × A // z.1 * z.2 = p} where
  toFun f := ⟨(f (t W p), f (u W p)), by rw [← map_mul, t_mul_u, map_natCast]⟩
  invFun z := lift p z.val.1 z.val.2 z.property
  left_inv f := hom_ext (lift_t _ _ _ _) (lift_u _ _ _ _)
  right_inv z := Subtype.ext (Prod.ext (lift_t _ _ _ _) (lift_u _ _ _ _))

end TauCeti.Prismatic.Gauge
