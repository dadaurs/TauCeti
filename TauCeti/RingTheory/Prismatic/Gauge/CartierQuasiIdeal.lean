/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierPushout

/-!
# The filtered Cartier–Witt quasi-ideal in a trivialization

For coordinates t and u with t u = p, the map d from the modified
module to the Witt ring is induced by multiplication by p on the Witt
summand and by t on the Frobenius kernel. We prove the quasi-ideal
identity on arbitrary elements of the pushout (Bhatt, *Prismatic
F-gauges*, Construction 3.3.2).
-/

@[expose] public noncomputable section

namespace TauCeti.Prismatic.WCart.Modified

open WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {u t : R} (h : t * u = p)

local notation "A" => WittVector p R
local notation "K" => sharp p R

/-- The lower middle vertical map d of diagram (3.3.2). -/
def d (h : t * u = p) : Modified p u →ₗ[A] A :=
  desc u (LinearMap.mulLeft A p) ((sharp p R).subtype.comp (sharp.action p R t))
    (fun x ↦ congrArg Subtype.val (sharp.chart_relation h x).symm)

/-- The composite from the top Witt module is multiplication by p. -/
@[simp]
theorem d_ofWitt (a : A) : d h (ofWitt p u a) = p * a := by
  change (p : A) * a + teichmuller p t * 0 = _
  rw [mul_zero, add_zero]

/-- The restriction of d to the kernel summand is multiplication by t. -/
@[simp]
theorem d_ofSharp (x : K) : d h (ofSharp p u x) = teichmuller p t * x.val := by
  change (p : A) * 0 + teichmuller p t * x.val = _
  rw [mul_zero, zero_add]

theorem d_cross (a : A) (x : K) :
    d h (ofSharp p u x) • ofWitt p u a = d h (ofWitt p u a) • ofSharp p u x := by
  rw [d_ofSharp, d_ofWitt, ← map_smul, smul_eq_mul, mul_comm _ a, ← mul_assoc]
  change ofWitt p u ((a * teichmuller p t) • x).val = _
  rw [ofWitt_coe, mul_smul, smul_comm (teichmuller p u), smul_comm (teichmuller p u),
    sharp.chart_relation h, mul_smul, smul_comm a, map_smul, map_smul]

theorem d_sharp_comm (x y : K) :
    d h (ofSharp p u x) • ofSharp p u y = d h (ofSharp p u y) • ofSharp p u x := by
  rw [d_ofSharp, d_ofSharp, ← map_smul, ← map_smul]
  apply congrArg (ofSharp p u)
  apply Subtype.ext
  change teichmuller p t * x.val * y.val = teichmuller p t * y.val * x.val
  exact mul_right_comm _ _ _

theorem d_witt_comm (a b : A) :
    d h (ofWitt p u a) • ofWitt p u b = d h (ofWitt p u b) • ofWitt p u a := by
  rw [d_ofWitt, d_ofWitt, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul,
    mul_right_comm (p : A) a b]

/-- The structural map of the modified module is a quasi-ideal. -/
theorem quasiIdeal (x y : Modified p u) : d h x • y = d h y • x := by
  obtain ⟨a, i, rfl⟩ := exists_rep u x
  obtain ⟨b, j, rfl⟩ := exists_rep u y
  simp only [map_add, add_smul, smul_add]
  rw [d_witt_comm h a b, d_sharp_comm h i j, d_cross h a j, d_cross h b i]
  exact add_add_add_comm _ _ _ _

end TauCeti.Prismatic.WCart.Modified
