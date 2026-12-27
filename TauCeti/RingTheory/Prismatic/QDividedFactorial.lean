/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.DividedRootFactorial
public import TauCeti.RingTheory.DeltaRing.QDividedPower
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Q-factorial divisibility in derived complete δ-rings

Bhatt and Scholze, *Prisms and prismatic cohomology*, Lemma 12.5.
We first use rank-one elements and only the Jacobson radical condition on
the ideal of definition. The version for a derived complete, p-torsion-free
ring follows by cancelling p in the equation for Frobenius.
-/

public section

namespace TauCeti.QCrys

open Ideal DeltaRing

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] {q x : A}

/-- The q-factorial divisibility lemma under Jacobson radical hypotheses.
No regularity is needed for rank-one inputs. -/
theorem qFactorial_dvd_pow_of_rankOne
    (h : (p : A) ∈ Ring.jacobson A) (hd : qInteger q p ∈ Ring.jacobson A)
    (hq : delta p q = 0) (hx : delta p x = 0) (hy : qInteger q p ∣ x ^ p) (n : ℕ) :
    qFactorial q n ∣ x ^ n := by
  obtain ⟨y, he⟩ := hy
  let t : RootDatum p A := ⟨qInteger q p, x, 0, y,
    isDistinguished_qInteger_of_delta_eq_zero hq hd, hd, h, he, hx.trans (zero_mul y).symm⟩
  exact ⟨_, (t.qFactorial_mul_qDividedPower (q := q) rfl
    (frobenius_apply_of_delta_eq_zero hq) n).symm⟩

/-- In a p-torsion-free δ-ring Frobenius detects rank-one elements. -/
theorem delta_eq_zero_of_frobenius_eq_pow (hr : IsLeftRegular (p : A))
    (hx : DeltaRing.frobenius p A x = x ^ p) : delta p x = 0 := by
  rw [frobenius_apply, add_eq_left] at hx
  exact hr (hx.trans (mul_zero _).symm)

/-- Bhatt and Scholze, Lemma 12.5, in the derived complete setting.
The only regularity hypothesis used here is p-torsion-freeness. -/
theorem qFactorial_dvd_pow_of_isDerivedComplete
    (h : IsDerivedComplete (span {(p : A)} ⊔ span {qInteger q p}) A)
    (hr : IsLeftRegular (p : A)) (hq : DeltaRing.frobenius p A q = q ^ p)
    (hx : DeltaRing.frobenius p A x = x ^ p)
    (hy : qInteger q p ∣ DeltaRing.frobenius p A x) (n : ℕ) :
    qFactorial q n ∣ x ^ n :=
  qFactorial_dvd_pow_of_rankOne
    (h.le_jacobson (mem_sup_left (mem_span_singleton_self _)))
    (h.le_jacobson (mem_sup_right (mem_span_singleton_self _)))
    (delta_eq_zero_of_frobenius_eq_pow hr hq) (delta_eq_zero_of_frobenius_eq_pow hr hx)
    (hx ▸ hy) n

end TauCeti.QCrys
