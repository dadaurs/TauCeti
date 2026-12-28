/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Ring
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Commuting actions of gauge coordinates

The two coordinates may act in a noncommutative algebra, in particular
an endomorphism ring. The only extra equation needed for a map out
of the commutative chart is that these actions commute.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open scoped IsMulCommutative

variable {W A : Type*} [CommRing W] [Ring A] [Algebra W A]
  (p : ℕ) (x y : A) (hc : Commute x y) (h : x * y = p)

/-- A commuting pair of operators with product `p` gives a representation
of the algebra of gauge coordinates. -/
def liftCommute : ReesRing W p →ₐ[W] A := by
  let S := Algebra.adjoin W ({x, y} : Set A)
  have : IsMulCommutative S :=
    Algebra.isMulCommutative_adjoin W (Set.pairwise_pair_of_symm_of_refl.mpr hc)
  let x' : S := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let y' : S := ⟨y, Algebra.subset_adjoin (by simp)⟩
  exact S.val.comp (lift p x' y' (by
    apply Subtype.ext
    exact h.trans (map_natCast S.val p).symm))

@[simp]
theorem liftCommute_t : liftCommute p x y hc h (t W p) = x := by
  unfold liftCommute
  simp only [AlgHom.comp_apply, lift_t]
  rfl

@[simp]
theorem liftCommute_u : liftCommute p x y hc h (u W p) = y := by
  unfold liftCommute
  simp only [AlgHom.comp_apply, lift_u]
  rfl

/-- Both composites being the scalar `p` characterizes representations. -/
def representationEquiv :
    (ReesRing W p →ₐ[W] A) ≃ {z : A × A // z.1 * z.2 = p ∧ z.2 * z.1 = p} where
  toFun f := ⟨(f (t W p), f (u W p)), by
    constructor
    · rw [← map_mul, t_mul_u, map_natCast]
    · rw [← map_mul, u_mul_t, map_natCast]⟩
  invFun z := liftCommute p z.val.1 z.val.2 (z.property.1.trans z.property.2.symm) z.property.1
  left_inv f := hom_ext (liftCommute_t _ _ _ _ _) (liftCommute_u _ _ _ _ _)
  right_inv z := Subtype.ext (Prod.ext (liftCommute_t _ _ _ _ _) (liftCommute_u _ _ _ _ _))

end TauCeti.Prismatic.Gauge
