/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.QDividedPower
public import TauCeti.RingTheory.Prismatic.NygaardDerivedComplete
import TauCeti.RingTheory.DeltaRing.Free

/-!
# The first Nygaard ideal is stable under the q-divided power operation

We apply δ to the equation defining γ. Commutation with Frobenius and
the congruence δ([p]q) ≡ 1 modulo [p]q show that the Frobenius of γ(x)
is again divisible by the q-integer. The divisibility holds even when
the q-integer is a zero divisor.
-/

public section

namespace TauCeti.QCrys

open DeltaRing Ideal

variable {p : ℕ} [hp : Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D] {q x : D}

local notation "d" => qInteger q p
local notation "φ" => DeltaRing.frobenius p D
local notation "N" => frobeniusPreimageIdeal p q

/-- Frobenius of the q-divided power in terms of a single division by the q-integer. -/
theorem frobenius_gamma (hx : x ∈ N) :
    φ (gamma p q x) = (1 - delta p d) * φ (gamma p q x + delta p x) -
      d ^ p * delta p (gamma p q x + delta p x) := by
  let y := gamma p q x + delta p x
  have he : gamma p q x = y - delta p x := (add_sub_cancel_right _ _).symm
  calc
    φ (gamma p q x) = φ y - delta p (φ x) := by
      rw [he, map_sub, delta_frobenius]
    _ = (1 - delta p d) * φ y - d ^ p * delta p y := by
      rw [← pAnalog_mul_gamma hx, delta_mul]
      change φ y - (d ^ p * delta p y + y ^ p * delta p d +
        p * delta p d * delta p y) = _
      rw [frobenius_apply]
      ring

/-- The first Nygaard ideal is γ-stable whenever q has δ equal to zero. -/
theorem gamma_mem_frobeniusPreimageIdeal (hq : delta p q = 0) (hx : x ∈ N) :
    gamma p q x ∈ N := by
  rw [mem_frobeniusPreimageIdeal, frobenius_gamma hx, ← mem_span_singleton]
  refine sub_mem (Ideal.mul_mem_right _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · rw [← neg_sub]
    exact neg_mem (delta_pAnalog_sub_one_mem hq)
  · exact Ideal.pow_mem_of_mem _ (mem_span_singleton_self _) _ hp.out.pos

/-- The first Nygaard ideal is a fixed point of the γ-ideal construction. -/
theorem gammaIdeal_frobeniusPreimageIdeal (hq : delta p q = 0) (hd : IsRegular d) :
    gammaIdeal hd N = N :=
  le_antisymm (gammaIdeal_le _ _)
    fun _ hx ↦ (mem_gammaIdeal hd).mpr ⟨hx, hx, gamma_mem_frobeniusPreimageIdeal hq hx⟩

/-- The first Nygaard ideal is derived complete for the same ideal of definition
as the original ring. -/
theorem isDerivedComplete_frobeniusPreimageIdeal
    (h : IsDerivedComplete (span {(p : D)} ⊔ span {d}) D) :
    IsDerivedComplete (span {(p : D)} ⊔ span {d}) N := by
  have he : N = (span {d}).comap φ := by
    ext x
    rw [mem_frobeniusPreimageIdeal, mem_comap, mem_span_singleton]
  rw [he]
  exact h.comap_of_fg (Submodule.fg_span_singleton _)
    (((isFrobeniusLift_frobenius p D).map_le_sup_span_natCast _).trans
      (sup_le le_rfl le_sup_left))

end TauCeti.QCrys
