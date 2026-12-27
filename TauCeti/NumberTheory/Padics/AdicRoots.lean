/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicTorus
public import TauCeti.RingTheory.AdicCompletion.Pow

/-!
# Compatible p-adic exponentiation along a system of roots

Each root is a principal unit for a larger ideal defining the same topology.
The resulting p-adic powers satisfy the change of level formula by density.
-/

public noncomputable section

namespace PadicInt

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (I : Ideal R)

/-- A system of units with compatible p-th powers and principal initial value. -/
structure AdicRoots where
  /-- The units, indexed by their denominator level. -/
  q : ℕ → Rˣ
  /-- Raising to the p-th power lowers the level. -/
  step : ∀ n, q (n + 1) ^ p = q n
  /-- The prime belongs to the defining ideal. -/
  prime_mem : (p : R) ∈ I
  /-- The initial unit reduces to one. -/
  sub_mem : (q 0 : R) - 1 ∈ I

namespace AdicRoots

variable {p I} (u : AdicRoots p I)

omit [Fact p.Prime] in
theorem pow_change {m n : ℕ} (h : m ≤ n) : u.q n ^ (p ^ (n - m)) = u.q m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Nat.succ_sub h, pow_succ', pow_mul, u.step, ih]

theorem root_pow_mem (n : ℕ) : ((u.q n : R) - 1) ^ (p ^ n) ∈ I := by
  by_cases h : I = ⊤
  · simp [h]
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr u.prime_mem)
  have e : u.q n ^ (p ^ n) = u.q 0 := by simpa using u.pow_change (Nat.zero_le n)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, sub_pow_char_pow,
    ← map_pow, ← Units.val_pow_eq_pow_val, e, map_one, one_pow, sub_eq_zero]
  exact (Ideal.Quotient.eq.mpr u.sub_mem).trans (map_one _)

/-- The ideal used to exponentiate the root at a given level. -/
abbrev levelIdeal (n : ℕ) := I ⊔ Ideal.span {(u.q n : R) - 1}

omit [Fact p.Prime] in
theorem level_prime (n : ℕ) : (p : R) ∈ u.levelIdeal n := Ideal.mem_sup_left u.prime_mem

omit [Fact p.Prime] in
theorem level_sub (n : ℕ) : (u.q n : R) - 1 ∈ u.levelIdeal n :=
  Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))

theorem level_radical (n : ℕ) : (u.levelIdeal n).radical = I.radical := by
  refine le_antisymm ?_ (Ideal.radical_mono le_sup_left)
  have h : u.levelIdeal n ≤ I.radical := sup_le Ideal.le_radical
    (by rw [Ideal.span_singleton_le_iff_mem]; exact ⟨p ^ n, u.root_pow_mem n⟩)
  exact (Ideal.radical_mono h).trans_eq (Ideal.radical_idem _)

variable [IsAdicComplete I R]

instance (n : ℕ) : IsAdicComplete (u.levelIdeal n) R :=
  IsAdicComplete.sup_span_singleton_of_pow_mem (u.root_pow_mem n)

/-- Exponentiation of the n-th root by a p-adic integer. -/
def power (n : ℕ) := adicPower (u.level_prime n) (u.level_sub n)

theorem power_intCast (n : ℕ) (a : ℤ) :
    u.power n (a : ℤ_[p]) = (↑(u.q n ^ a) : R) :=
  adicPower_intCast (u.level_prime n) (u.level_sub n) (u.q n) rfl a

theorem power_natCast (n a : ℕ) :
    u.power n (a : ℤ_[p]) = (u.q n : R) ^ a :=
  adicPower_natCast (u.level_prime n) (u.level_sub n) a

theorem power_add (n : ℕ) (x y : ℤ_[p]) :
    u.power n (x + y) = u.power n x * u.power n y :=
  adicPower_add (u.level_prime n) (u.level_sub n) x y

variable [t : TopologicalSpace R] (ht : t = I.adicTopology) (hI : I.FG)

include ht hI in
theorem continuous_power (n : ℕ) : Continuous (u.power n) :=
  continuous_adicPower (u.level_prime n) (u.level_sub n)
    (ht.trans (Ideal.adicTopology_eq_of_radical_eq hI
      (Submodule.FG.sup hI (Submodule.fg_span_singleton _)) (u.level_radical n).symm))

variable [T2Space R]

include ht hI in
theorem power_change {m n : ℕ} (h : m ≤ n) (x : ℤ_[p]) :
    u.power n ((p : ℤ_[p]) ^ (n - m) * x) = u.power m x := by
  refine congrFun (denseRange_natCast.equalizer
    ((u.continuous_power ht hI n).comp (continuous_const.mul continuous_id))
    (u.continuous_power ht hI m) ?_) x
  funext a
  change u.power n ((p : ℤ_[p]) ^ (n - m) * (a : ℤ_[p])) = u.power m (a : ℤ_[p])
  rw [← Nat.cast_pow, ← Nat.cast_mul, power_natCast, power_natCast, pow_mul,
    ← Units.val_pow_eq_pow_val, u.pow_change h]

end AdicRoots

end PadicInt
