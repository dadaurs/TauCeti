/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueLine
public import TauCeti.RingTheory.Prismatic.Gauge.Action
public import TauCeti.RingTheory.Prismatic.Gauge.RingMonomial

/-!
# A shifted gauge line is generated freely at its distinguished index

We identify every homogeneous vector in the direct sum of the line with
a scalar multiple of a normal monomial applied to the generator. This
works over rings with p-torsion.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.line

open Diagram

variable (W : Type*) [CommRing W] (p : ℕ) (s : ℤ)

local notation "L" => line W p s

/-- Rees action with the shift explicit, since the summands of all lines are W. -/
@[expose, instance_reducible]
def lineModule : Module (ReesRing W p) (L).Total := (L).reesModule

attribute [local instance] lineModule

/-- Distinguished generator in filtration index s. -/
def generator : (L).Total := (L).incl s 1

/-- On each summand, the normalized monomial acts without a power of p. -/
theorem monomial_smul_generator (i : ℤ) :
    monomial W p (s - i) • generator W p s = (L).incl i 1 := by
  induction i using Int.inductionOn' _ s with
  | zero => rw [sub_self, monomial_zero, one_smul, generator]
  | succ i hi ih =>
    have h : monomial W p (s - (i + 1)) = u W p * monomial W p (s - i) := by
      rw [← monomial_neg_one, monomial_mul,
        show (-1 : ℤ).toNat + (s - i).toNat - (-1 + (s - i)).toNat = 0 by omega,
        pow_zero, one_smul, show -1 + (s - i) = s - (i + 1) by omega]
    rw [h, mul_smul, ih, u_smul_incl, u_apply, ite_eq_right (not_lt.mpr hi)]
  | pred i hi ih =>
    have h : monomial W p (s - (i - 1)) = t W p * monomial W p (s - i) := by
      rw [← monomial_one, monomial_mul,
        show (1 : ℤ).toNat + (s - i).toNat - (1 + (s - i)).toNat = 0 by omega,
        pow_zero, one_smul, show 1 + (s - i) = s - (i - 1) by omega]
    have he := (L).t_smul_incl (i - 1) 1
    rw [t_apply, ite_eq_left (by omega), sub_add_cancel] at he
    rw [h, mul_smul, ih, he]

theorem smul_monomial_generator (i : ℤ) (x : W) :
    (x • monomial W p (s - i)) • generator W p s = (L).incl i x := by
  rw [Algebra.smul_def x (monomial W p (s - i)), mul_smul, monomial_smul_generator]
  rw [(L).algebraMap_smul, ← map_smul, smul_eq_mul, mul_one]

/-- Send the distinguished generator to one. -/
def coordinates : (L).Total →ₗ[W] ReesRing W p :=
  DirectSum.toModule W ℤ _ fun i ↦
    LinearMap.toSpanSingleton W (ReesRing W p) (monomial W p (s - i))

theorem coordinates_incl (i : ℤ) (x : W) :
    coordinates W p s ((L).incl i x) = x • monomial W p (s - i) := by
  rw [coordinates, incl, DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply]

theorem smul_coordinates (x : (L).Total) :
    coordinates W p s x • generator W p s = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_smul (ReesRing W p) (generator W p s)
  | of i x =>
    change coordinates W p s ((L).incl i x) • generator W p s = (L).incl i x
    rw [coordinates_incl, smul_monomial_generator]
  | add _ _ hx hy => rw [map_add, add_smul, hx, hy]

theorem coordinates_smul_generator (r : ReesRing W p) :
    coordinates W p s (r • generator W p s) = r := by
  induction r using monomial_induction W p with
  | term x i =>
    obtain ⟨j, rfl⟩ : ∃ j, i = s - j := ⟨s - i, by omega⟩
    rw [smul_monomial_generator, coordinates_incl]
  | add _ _ hx hy => rw [add_smul, map_add, hx, hy]

/-- A shifted gauge line is freely generated over the Rees ring. -/
def free : ReesRing W p ≃ₗ[ReesRing W p] (L).Total :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (generator W p s))
    ⟨Function.LeftInverse.injective (coordinates_smul_generator W p s),
      Function.RightInverse.surjective (smul_coordinates W p s)⟩

theorem free_apply (r : ReesRing W p) : free W p s r = r • generator W p s := by rfl

theorem free_symm_incl (i : ℤ) (x : W) :
    (free W p s).symm ((L).incl i x) = x • monomial W p (s - i) := by
  rw [LinearEquiv.symm_apply_eq, free_apply, smul_monomial_generator]

end TauCeti.Prismatic.Gauge.line
