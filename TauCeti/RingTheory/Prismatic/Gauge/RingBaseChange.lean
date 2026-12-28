/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingRees
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Base change of the gauge chart

The presentation and its normal monomials commute with arbitrary extension
of the coefficient ring. In particular no flatness is needed for reduction
to characteristic p.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open scoped TensorProduct

variable (W V : Type*) [CommRing W] [CommRing V] [Algebra W V] (p : ℕ)

/-- Extend the coefficients and preserve the coordinates. -/
def extend : ReesRing W p →ₐ[W] ReesRing V p :=
  lift p (t V p) (u V p) (t_mul_u V p)

@[simp]
theorem extend_t : extend W V p (t W p) = t V p := lift_t _ _ _ _

@[simp]
theorem extend_u : extend W V p (u W p) = u V p := lift_u _ _ _ _

@[simp]
theorem extend_monomial (i : ℤ) : extend W V p (monomial W p i) = monomial V p i := by
  obtain ⟨j, rfl⟩ := neg_surjective i
  simp [monomial_neg]

theorem extend_piece (i : ℤ) (a : W) :
    extend W V p (pieceEquiv W p i a) = pieceEquiv V p i (algebraMap W V a) := by
  rw [pieceEquiv_apply, pieceEquiv_apply, map_smul, extend_monomial]
  exact (IsScalarTower.algebraMap_smul V a _).symm

/-- The canonical map from the base change of the chart. -/
def fromTensor : V ⊗[W] ReesRing W p →ₐ[V] ReesRing V p :=
  AlgHom.liftEquiv W V _ _ (extend W V p)

@[simp]
theorem fromTensor_tmul (a : V) (x : ReesRing W p) :
    fromTensor W V p (a ⊗ₜ[W] x) = a • extend W V p x := by
  exact AlgHom.liftEquiv_tmul _ _ _

/-- Send both coordinates to the right tensor factor. -/
def toTensor : ReesRing V p →ₐ[V] V ⊗[W] ReesRing W p :=
  let f : ReesRing W p →ₐ[W] V ⊗[W] ReesRing W p := Algebra.TensorProduct.includeRight
  lift p (f (t W p)) (f (u W p)) (by rw [← map_mul, t_mul_u, map_natCast])

@[simp]
theorem toTensor_t : toTensor W V p (t V p) = 1 ⊗ₜ[W] t W p := lift_t _ _ _ _

@[simp]
theorem toTensor_u : toTensor W V p (u V p) = 1 ⊗ₜ[W] u W p := lift_u _ _ _ _

/-- Base change is an isomorphism for every commutative coefficient algebra. -/
def baseChange : V ⊗[W] ReesRing W p ≃ₐ[V] ReesRing V p :=
  AlgEquiv.ofAlgHom (fromTensor W V p) (toTensor W V p)
    (hom_ext (by simp) (by simp)) (by
      apply Algebra.TensorProduct.ext_ring
      exact hom_ext (by simp) (by simp))

@[simp]
theorem baseChange_tmul (a : V) (x : ReesRing W p) :
    baseChange W V p (a ⊗ₜ[W] x) = a • extend W V p x :=
  fromTensor_tmul W V p a x

end TauCeti.Prismatic.Gauge
