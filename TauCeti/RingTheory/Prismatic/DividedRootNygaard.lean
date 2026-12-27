/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.DividedRootFactorial
public import TauCeti.RingTheory.Prismatic.DividedRoot
import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Nygaard symbols of q-divided coordinates

Write `b n` for the normalized powers of a rank-one coordinate. We calculate
their divided Frobenius on the actual Nygaard graded quotient. Its value
at the symbol of `b n` is the reduction of a unit times `b (n * p)`.
Consequently the symbol vanishes exactly when the shifted monomial belongs
to the prism ideal. This description includes prisms in which the higher
q-factorials can be zero divisors.

See Bhatt and Scholze, *Prisms and prismatic cohomology*, §12.2.
-/

public noncomputable section

namespace TauCeti

open QCrys Ideal Prismatic.Nygaard DeltaRing

variable {p : ℕ} [hp : Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D] {q : D}

namespace DeltaRing.RootDatum

variable (t : RootDatum p D) (hd : t.d = qInteger q p)
  (hq : frobenius p D q = q ^ p) (hc : t.c = 0) (hr : IsRegular t.d)

local notation "φ" => frobenius p D
local notation "J" => span {(t.d : D)}
local notation "b" => t.qDividedPower q

include hd hq hc in
/-- The n-th normalized power lies in the n-th Nygaard ideal. -/
theorem qDividedPower_mem_fil (n : ℕ) : b n ∈ fil φ J n := by
  rw [mem_fil_span_singleton_iff, t.frobenius_qDividedPower hd hq hc]
  exact dvd_mul_right _ _

/-- The symbol of a normalized power in the graded quotient. -/
def qSymbol (n : ℕ) : gr φ J n :=
  Submodule.Quotient.mk (⟨b n, t.qDividedPower_mem_fil hd hq hc n⟩ : fil φ J n)

/-- The divided Frobenius of a normalized power with its exact unit coefficient. -/
theorem dividedFrobenius_qDividedPower (n : ℕ) :
    dividedFrobenius φ hr n ⟨b n, t.qDividedPower_mem_fil hd hq hc n⟩ =
      qFactorialAway q p (n * p) * b (n * p) := by
  rw [dividedFrobenius_eq_iff]
  exact (t.frobenius_qDividedPower hd hq hc n).symm

/-- The symbol maps to the shifted monomial up to the prime-to-p factor. -/
theorem grDividedFrobenius_qSymbol (n : ℕ) :
    grDividedFrobenius φ hr n (t.qSymbol hd hq hc n) =
      Ideal.Quotient.mk J (qFactorialAway q p (n * p) * b (n * p)) := by
  rw [qSymbol, grDividedFrobenius_mk, t.dividedFrobenius_qDividedPower hd hq hc hr]
  rfl

include hr in
/-- The first obstruction to a higher Nygaard degree is exactly divisibility
of the shifted q-divided power by the orientation. -/
theorem qSymbol_eq_zero_iff (n : ℕ) :
    t.qSymbol hd hq hc n = 0 ↔ t.d ∣ b (n * p) := by
  have h := isUnit_qFactorialAway t.natCast_mem_jacobson (hd ▸ t.mem_jacobson) (n * p)
  rw [← (grDividedFrobenius_injective φ hr n).eq_iff, map_zero,
    t.grDividedFrobenius_qSymbol hd hq hc hr, Ideal.Quotient.eq_zero_iff_mem,
    mem_span_singleton]
  exact h.dvd_mul_left

end DeltaRing.RootDatum

namespace Prism

variable {P : Prism p D} {x : D} (hI : P.ideal = span {qInteger q p})
  (hx : x ∈ fil (DeltaRing.frobenius p D) P.ideal 1) (hδ : delta p x = 0)

/-- Integral q-factorial formula in a prism, with the quotient specified. -/
theorem qFactorial_mul_qRootDatum_qDividedPower (hq : delta p q = 0) (n : ℕ) :
    qFactorial q n * (qRootDatum hI hx hδ).qDividedPower q n = x ^ n := by
  let t := qRootDatum hI hx hδ
  simpa only [t, qRootDatum_x] using t.qFactorial_mul_qDividedPower
    (qRootDatum_d hI hx hδ) (frobenius_apply_of_delta_eq_zero hq) n

include hI hx hδ in
/-- The q-factorial divisibility of Bhatt and Scholze, Lemma 12.5, for any
rank-one coordinate in the first Nygaard ideal of a q-oriented prism. -/
theorem qFactorial_dvd_pow_of_mem_fil_one (hq : delta p q = 0) (n : ℕ) :
    qFactorial q n ∣ x ^ n :=
  ⟨_, (qFactorial_mul_qRootDatum_qDividedPower hI hx hδ hq n).symm⟩

/-- Maps of prisms take all normalized powers to normalized powers, without
a regularity assumption on the target q-factorials. -/
theorem Hom.map_qRootDatum_qDividedPower {E : Type*} [CommRing E] [DeltaRing p E]
    {Q : Prism p E} (g : Hom P Q) (n : ℕ) :
    g ((qRootDatum hI hx hδ).qDividedPower q n) =
      (qRootDatum (g.ideal_eq_span_qInteger hI) (g.mem_fil_one hx)
        (g.delta_eq_zero hδ)).qDividedPower (g q) n := by
  have hr : IsRegular (qInteger (g q) p) :=
    (⟨_, g.ideal_eq_span_qInteger hI⟩ : Orientation Q).isRegular
  have he : x ∈ frobeniusPreimageIdeal p q := by rw [← fil_one_qInteger, ← hI]; exact hx
  refine RootDatum.map_qDividedPower _ (qRootDatum_d hI hx hδ) _ g.isDeltaMap ?_ ?_ ?_ ?_ n
  · simp only [qRootDatum_d, map_qInteger, Hom.coe_toRingHom]
  · simp only [qRootDatum_c, map_zero]
  · simp only [qRootDatum_x, Hom.coe_toRingHom]
  · simpa only [qRootDatum_y, Hom.coe_toRingHom] using g.isDeltaMap.map_gamma hr he

include hI in
/-- Compatible roots of a coordinate killed by the p-th power in the reduction
admit q-divided powers after lifting to a bounded prism. -/
theorem IsBounded.qFactorial_dvd_pow_liftRoots {M : Type*} [CommMonoid M] [PerfectRing M p]
    (h : P.IsBounded) (f : M →* D ⧸ P.ideal) {m : M} (hm : f m ^ p = 0)
    (hq : delta p q = 0) (n : ℕ) : qFactorial q n ∣ h.liftRoots f m ^ n :=
  qFactorial_dvd_pow_of_mem_fil_one hI ((h.liftRoots_mem_fil_one_iff f m).mpr hm)
    (h.delta_liftRoots f m) hq n

end Prism

end TauCeti
