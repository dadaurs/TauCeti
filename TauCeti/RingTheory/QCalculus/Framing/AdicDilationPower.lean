/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicDilationComparison

/-!
# Frobenius dilation by arbitrary powers of p

At level r the nondivisible weights need not have a unit q-integer.
Instead one coordinate has q-integer dividing the q-integer of p^r.
This suffices for the divided Koszul retraction.
-/

public noncomputable section

namespace TauCeti.QTorus

open QCrys CategoryTheory

variable {R : Type*} [CommRing R] {I : Ideal R} [IsAdicComplete I R]
  {p : ℕ} [Fact p.Prime] {q : Rˣ} (hp : (p : R) ∈ I) (hq : (q : R) - 1 ∈ I)

include hp hq

theorem laurentQInteger_dvd_prime_pow (r : ℕ) {n : ℤ} (hn : ¬ (p : ℤ) ^ r ∣ n) :
    laurentQInteger q n ∣ laurentQInteger q ((p : ℤ) ^ r) := by
  induction r generalizing q n with
  | zero => simp at hn
  | succ r ih =>
    by_cases e : (p : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := e
      rw [pow_succ', laurentQInteger_mul, laurentQInteger_mul]
      apply mul_dvd_mul_left
      apply ih
      · rw [← sub_one_mul_laurentQInteger]
        exact I.mul_mem_right _ hq
      · intro h
        exact hn (by rw [pow_succ']; exact mul_dvd_mul_left _ h)
    · exact (isUnit_laurentQInteger_of_not_dvd hp hq e).dvd

theorem quasiIso_adicDilationMap_pow (ι : Type*) [Finite ι] [LinearOrder ι] (r : ℕ)
    (ha : IsSMulRegular R (laurentQInteger q ((p ^ r : ℕ) : ℤ))) :
    QuasiIso (adicDilationMap I q (p ^ r) ι ha (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) := by
  apply quasiIso_adicDilationMap_of_dvd
  intro n hn
  rw [Nat.cast_pow] at hn ⊢
  exact laurentQInteger_dvd_prime_pow hp hq r hn

end TauCeti.QTorus
