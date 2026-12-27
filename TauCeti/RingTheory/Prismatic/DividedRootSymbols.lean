/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.DividedRootProduct
public import TauCeti.RingTheory.DividedPowerAlgebra.RankOne

/-!
# The divided power law on the Nygaard symbols of a rank-one coordinate

For a regular orientation `d = [p]_q`, the q-divided powers of a rank-one root
datum have *ordinary* divided powers as symbols. The coefficient becomes the
ordinary binomial coefficient because `φ(q) = q^p` reduces to one modulo `d`.
The resulting sequence in the reduction gives an algebra map out of the
rank-one divided power algebra. No torsion condition on the reduction is needed.
-/

public noncomputable section

namespace TauCeti.DeltaRing.RootDatum

open QCrys Ideal Prismatic.Nygaard DividedPowerAlgebra

variable {p : ℕ} [hp : Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D] {q : D}
  (t : RootDatum p D) (hd : t.d = qInteger q p) (hq : delta p q = 0)
  (hc : t.c = 0) (hr : IsRegular t.d)

local notation "φ" => frobenius p D
local notation "J" => span {(t.d : D)}
local notation "π" => Ideal.Quotient.mk J
local notation "b" => t.qDividedPower q
local notation "hb" => t.qDividedPower_mem_fil hd (frobenius_apply_of_delta_eq_zero hq) hc
local notation "σ" => t.qSymbol hd (frobenius_apply_of_delta_eq_zero hq) hc
local notation "G" => grDividedFrobenius φ hr

include hd hq in
/-- Frobenius followed by reduction turns the integral carry coefficient
into the usual binomial coefficient. -/
theorem mk_frobenius_qCarryCoeff (m n : ℕ) :
    π (φ (qCarryCoeff q p m n)) = (m + n).choose m := by
  have he : π (φ q) = 1 := by
    rw [frobenius_apply_of_delta_eq_zero hq, ← map_one π, Ideal.Quotient.eq,
      mem_span_singleton, hd, ← qInteger_mul_sub_one]
    exact dvd_mul_right _ _
  have hj : qInteger q p ∈ Ring.jacobson D := hd ▸ t.mem_jacobson
  rw [qCarryCoeff_eq_gaussianBinomial t.natCast_mem_jacobson hj, map_gaussianBinomial,
    map_gaussianBinomial, he, gaussianBinomial_one]

/-- Divided Frobenius carries products of normalized powers to the ordinary
divided power law in the reduction. -/
theorem grDividedFrobenius_qSymbol_mul (m n : ℕ) :
    G m (σ m) * G n (σ n) = (m + n).choose m • G (m + n) (σ (m + n)) := by
  have he : (⟨b m * b n, mul_mem_fil (hb m) (hb n)⟩ : fil φ J (m + n)) =
      qCarryCoeff q p m n • (⟨b (m + n), hb (m + n)⟩ : fil φ J (m + n)) :=
    Subtype.ext (t.qDividedPower_mul_qDividedPower hd hq m n)
  have hφ (i : ℕ) : G i (σ i) = π (dividedFrobenius φ hr i ⟨b i, hb i⟩) := by
    rw [grDividedFrobenius_qSymbol,
      t.dividedFrobenius_qDividedPower hd (frobenius_apply_of_delta_eq_zero hq) hc hr]
  rw [hφ, hφ, hφ, ← map_mul, ← dividedFrobenius_mul, he, map_smulₛₗ,
    smul_eq_mul, map_mul, t.mk_frobenius_qCarryCoeff hd hq, nsmul_eq_mul]

include hr in
/-- In the actual Nygaard quotient the product of the degree `m` and degree `n`
symbols is the ordinary binomial multiple of the degree `m + n` symbol. -/
theorem mk_qDividedPower_mul (m n : ℕ) :
    (Submodule.Quotient.mk (⟨b m * b n, mul_mem_fil (hb m) (hb n)⟩ : fil φ J (m + n)) :
      gr φ J (m + n)) = (m + n).choose m • σ (m + n) := by
  apply grDividedFrobenius_injective φ hr
  rw [map_nsmul, ← t.grDividedFrobenius_qSymbol_mul hd hq hc hr,
    grDividedFrobenius_mk,
    dividedFrobenius_mul hr (hb m) (hb n), Ideal.Quotient.mk_eq_mk, map_mul,
    t.dividedFrobenius_qDividedPower hd (frobenius_apply_of_delta_eq_zero hq) hc hr,
    t.dividedFrobenius_qDividedPower hd (frobenius_apply_of_delta_eq_zero hq) hc hr,
    grDividedFrobenius_qSymbol, grDividedFrobenius_qSymbol]

/-- The degree-zero symbol maps to the unit of the reduction. -/
theorem grDividedFrobenius_qSymbol_zero : G 0 (σ 0) = 1 := by
  have h := t.qFactorial_mul_qDividedPower hd (frobenius_apply_of_delta_eq_zero hq) 0
  rw [qFactorial_zero, one_mul, pow_zero] at h
  rw [grDividedFrobenius_qSymbol, zero_mul, h]
  simp [qFactorialAway]

/-- The divided power algebra map determined by the reduced divided Frobenius
of every normalized power, over arbitrary coefficients acting on the reduction. -/
def qSymbolHom (R : Type*) [CommRing R] [Algebra R (D ⧸ J)] :
    DividedPowerAlgebra R R →ₐ[R] (D ⧸ J) :=
  liftRankOne (R := R) (A := D ⧸ J) (fun i ↦ G i (σ i))
    (t.grDividedFrobenius_qSymbol_zero hd hq hc hr)
    (t.grDividedFrobenius_qSymbol_mul hd hq hc hr)

/-- The standard basis vector of degree `n` maps to the divided Frobenius
of the `n`-th Nygaard symbol. -/
@[simp]
theorem qSymbolHom_dp (R : Type*) [CommRing R] [Algebra R (D ⧸ J)] (n : ℕ) :
    t.qSymbolHom hd hq hc hr R (dp R n (1 : R)) = G n (σ n) :=
  liftRankOne_dp_at_one _ _ _ _

/-- The first divided power maps to the reduction of the first divided coordinate. -/
theorem qSymbolHom_dp_one (R : Type*) [CommRing R] [Algebra R (D ⧸ J)] :
    t.qSymbolHom hd hq hc hr R (dp R 1 (1 : R)) = π t.y := by
  have h := t.qFactorial_mul_qDividedPower hd (frobenius_apply_of_delta_eq_zero hq) 1
  rw [qFactorial_one, one_mul, pow_one] at h
  have he := t.frobenius_qDividedPower hd (frobenius_apply_of_delta_eq_zero hq) hc 1
  rw [pow_one, h, frobenius_apply, t.delta_eq, hc, zero_mul, mul_zero, add_zero, t.pow_eq] at he
  rw [qSymbolHom_dp, grDividedFrobenius_qSymbol, ← hr.left he]

/-- The divided powers in the reduction are detected by divisibility of the
shifted normalized powers upstairs. -/
theorem qSymbolHom_dp_eq_zero_iff (R : Type*) [CommRing R] [Algebra R (D ⧸ J)] (n : ℕ) :
    t.qSymbolHom hd hq hc hr R (dp R n (1 : R)) = 0 ↔ t.d ∣ b (n * p) := by
  rw [qSymbolHom_dp, map_eq_zero_iff _ (grDividedFrobenius_injective φ hr n),
    t.qSymbol_eq_zero_iff hd (frobenius_apply_of_delta_eq_zero hq) hc hr]

end TauCeti.DeltaRing.RootDatum
