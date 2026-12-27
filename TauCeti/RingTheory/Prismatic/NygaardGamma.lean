/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.QDividedPower
public import TauCeti.RingTheory.Prismatic.Nygaard

/-!
# The q-divided power operation and the first Nygaard step

The q-divided power operation `γ` is defined on the first Nygaard ideal for
`d = [p]_q`. The first divided Frobenius is `γ + δ`, so in particular it is `γ`
on rank-one coordinates. Higher steps can be tested by divisibility of this sum.
These equalities are compatible with δ-maps preserving the parameter.
-/

public section

namespace TauCeti

open Ideal DeltaRing QCrys

variable {p : ℕ} [Fact p.Prime] {D E : Type*} [CommRing D] [CommRing E]
  [DeltaRing p D] [DeltaRing p E] {q x : D} {f : D →+* E}

/-- A δ-map preserves the domain of the q-divided power operation. -/
theorem DeltaRing.IsDeltaMap.mem_frobeniusPreimageIdeal (hf : IsDeltaMap p f)
    (hx : x ∈ frobeniusPreimageIdeal p q) :
    f x ∈ frobeniusPreimageIdeal p (f q) := by
  rw [QCrys.mem_frobeniusPreimageIdeal] at hx ⊢
  simpa only [map_qInteger, hf.map_frobenius] using map_dvd f hx

/-- The q-divided power of an element in the Frobenius preimage is natural
when the target q-integer is regular. -/
theorem DeltaRing.IsDeltaMap.map_gamma (hf : IsDeltaMap p f)
    (hr : IsRegular (qInteger (f q) p)) (hx : x ∈ frobeniusPreimageIdeal p q) :
    f (gamma p q x) = gamma p (f q) (f x) := by
  symm
  apply gamma_eq_of_mul_eq hr
  simpa only [map_mul, map_add, map_qInteger, hf.map_delta, hf.map_frobenius] using
    congrArg f (pAnalog_mul_gamma hx)

namespace Prismatic.Nygaard

/-- The first Nygaard ideal is the domain of the q-divided power. -/
theorem fil_one_qInteger (q : D) :
    fil (DeltaRing.frobenius p D) (span {qInteger q p}) 1 = frobeniusPreimageIdeal p q := by
  ext x
  rw [mem_fil_span_singleton_iff, pow_one, QCrys.mem_frobeniusPreimageIdeal]

variable (hd : IsRegular (qInteger q p))

/-- The first divided Frobenius is the sum of γ and δ. -/
theorem dividedFrobenius_one_eq_gamma_add_delta
    (x : fil (DeltaRing.frobenius p D) (span {qInteger q p}) 1) :
    dividedFrobenius (DeltaRing.frobenius p D) hd 1 x =
      gamma p q x.val + delta p x.val := by
  have hx : x.val ∈ frobeniusPreimageIdeal p q := by
    simpa only [QCrys.mem_frobeniusPreimageIdeal, pow_one] using
      (mem_fil_span_singleton_iff.mp x.property)
  rw [dividedFrobenius_eq_iff, pow_one, pAnalog_mul_gamma hx]

include hd in
/-- This test for higher Nygaard steps needs regularity of the first denominator only. -/
theorem mem_fil_succ_iff_dvd_gamma_add_delta (hx : x ∈ frobeniusPreimageIdeal p q) (n : ℕ) :
    x ∈ fil (DeltaRing.frobenius p D) (span {qInteger q p}) (n + 1) ↔
      qInteger q p ^ n ∣ gamma p q x + delta p x := by
  rw [mem_fil_span_singleton_iff, pow_succ', ← pAnalog_mul_gamma hx, hd.left.dvd_cancel_left]

/-- On rank-one coordinates the first graded comparison is represented by γ modulo
the q-integer. -/
theorem grDividedFrobenius_one_eq_gamma
    (x : fil (DeltaRing.frobenius p D) (span {qInteger q p}) 1) (hδ : delta p x.val = 0) :
    grDividedFrobenius (DeltaRing.frobenius p D) hd 1 (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk (span {qInteger q p}) (gamma p q x.val) := by
  rw [grDividedFrobenius_mk, dividedFrobenius_one_eq_gamma_add_delta, hδ, add_zero]
  rfl

end Prismatic.Nygaard
end TauCeti
