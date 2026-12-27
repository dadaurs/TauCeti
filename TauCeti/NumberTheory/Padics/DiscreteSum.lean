/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.QuotientTower

/-!
# Summation on the p-adic integers with discrete coefficients

For functions into a discrete abelian group of bounded p-power exponent, the
partial sums again factor through a finite congruence quotient. An increase
in level by the exponent suffices.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]

private theorem sum_mod_period (f : ℕ → M) (d e : ℕ)
    (hf : ∀ i, f (d + i) = f i) (he : ∀ x : M, e • x = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n % (d * e)), f i = ∑ i ∈ Finset.range n, f i := by
  have step (a : ℕ) : ∑ i ∈ Finset.range (d + a), f i =
      ∑ i ∈ Finset.range d, f i + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [hf]
  have iter (b a : ℕ) : ∑ i ∈ Finset.range (d * b + a), f i =
      b • ∑ i ∈ Finset.range d, f i + ∑ i ∈ Finset.range a, f i := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, Nat.add_comm (d * b), Nat.add_assoc, step, ih,
        succ_nsmul]
      abel
  conv_rhs => rw [← Nat.mod_add_div n (d * e), Nat.add_comm, Nat.mul_assoc, iter,
    mul_smul, show e • ((n / (d * e)) • ∑ i ∈ Finset.range d, f i) = 0 from he _, zero_add]

variable [TopologicalSpace M] [DiscreteTopology M]

/-- The continuous extension of the partial sums, normalized to vanish at zero. -/
theorem exists_continuous_sum_discrete (f : ℤ_[p] → M) (hf : Continuous f)
    (e : ℕ) (he : ∀ x : M, p ^ e • x = 0) :
    ∃ F : ℤ_[p] → M, Continuous F ∧ ∀ n : ℕ, F n = ∑ i ∈ Finset.range n, f i := by
  obtain ⟨d, g, hg⟩ :=
    ((IsLocallyConstant.iff_continuous _).mpr hf).exists_comp_toZModPow_eq
  let S (n : ℕ) := ∑ i ∈ Finset.range n, f i
  refine ⟨fun x ↦ S (toZModPow (d + e) x).val,
    (continuous_of_discreteTopology (f := fun x : ZMod (p ^ (d + e)) ↦ S x.val)).comp
      (continuous_toZModPow _), ?_⟩
  intro n
  beta_reduce
  rw [map_natCast, ZMod.val_natCast, pow_add]
  refine sum_mod_period (fun i ↦ f i) _ _ ?_ he _
  intro i
  simp only [← hg, Function.comp_apply, Nat.cast_add, map_add, map_natCast,
    ZMod.natCast_self, zero_add]

end PadicInt
