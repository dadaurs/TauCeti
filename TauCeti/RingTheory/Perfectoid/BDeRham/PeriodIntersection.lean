/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Ainf
public import TauCeti.RingTheory.Perfectoid.BDeRham.Logarithm
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel

/-!
# Recovering integral coefficients from de Rham periods

The integral Witt ring inside its localization at μ is detected by integrality
after every nonnegative Frobenius iterate followed by the de Rham period map.
The infinite Witt specialization kernel detects one factor of μ at a time.
-/

public section

noncomputable section

namespace TauCeti

/-- A family of maps detecting divisibility by a single element detects integrality
in the localization at that element, provided the extended maps agree. -/
theorem mem_range_localization_iff_forall {A D R B ι : Type*} [CommRing A] [CommRing D]
    [CommRing R] [CommRing B] [Algebra A D] (t : A) [IsLocalization.Away t D]
    (g : ι → A →+* R) (j : R →+* B) (hj : Function.Injective j) (q : ι → D →+* B)
    (hq : ∀ i a, q i (algebraMap A D a) = j (g i a))
    (ht : ∀ a, (∀ i, g i t ∣ g i a) → t ∣ a) (x : D) :
    x ∈ Set.range (algebraMap A D) ↔ ∀ i, q i x ∈ Set.range j := by
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨g i a, (hq i a).symm⟩
  intro hx
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t x
  induction n generalizing a with
  | zero => exact ⟨a, by simpa using ha.symm⟩
  | succ n ih =>
    have hd : t ∣ a := by
      apply ht
      intro i
      obtain ⟨b, hb⟩ := hx i
      refine ⟨b * g i t ^ n, hj ?_⟩
      rw [← hq, ← ha, map_mul, map_pow, hq, ← hb, map_mul, map_mul, map_pow, pow_succ]
      ac_rfl
    obtain ⟨c, rfl⟩ := hd
    apply ih c
    apply (IsLocalization.Away.algebraMap_isUnit t (S := D)).mul_right_cancel
    rw [mul_assoc, ← pow_succ, ha, map_mul, mul_comm]

namespace Perfectoid

open scoped BDeRham
open _root_.Ideal (span)

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {ε : PreTilt R p} (hε : ε.untilt = 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})

include hε in
/-- Every forward Frobenius translate of the period inverted in a BKF module
is already a unit in the integral de Rham period ring. -/
theorem isUnit_toBDeRhamPlus_iterate_xiTilde (i : ℕ) :
    IsUnit (toBDeRhamPlus R p
      ((WittVector.frobeniusEquiv p (PreTilt R p))^[i] (xiTilde p ε))) := by
  rw [iterate_frobeniusEquiv_xiTilde, isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero _ _
    (maximalIdeal_bDeRhamPlus_of_isAlgClosed p C R), fontaineThetaBDeRhamPlus_toBDeRhamPlus,
    PreTilt.fontaineTheta_xiTilde _ (by simp [hε])]
  have hp : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact fun h ↦ hp (IsLocalization.injective (Localization.Away (p : R))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp)) (by rwa [map_zero]))

include hε hker in
theorem isUnit_iterate_mu_deRham (i : ℕ) :
    IsUnit (algebraMap (WittVector p (PreTilt R p)) (BDeRham R p)
      ((WittVector.frobeniusEquiv p (PreTilt R p))^[i] (mu p ε))) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, BDeRham.algebraMap_ainf_apply]
    exact PreTilt.isUnit_algebraMap_toBDeRhamPlus_mu
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hker
      (maximalIdeal_bDeRhamPlus_of_isAlgClosed p C R)
  | succ i ih =>
    rw [Function.iterate_succ_apply, frobeniusEquiv_mu_eq_xiTilde_mul, iterate_map_mul, map_mul]
    refine IsUnit.mul ?_ ih
    rw [BDeRham.algebraMap_ainf_apply]
    exact (isUnit_toBDeRhamPlus_iterate_xiTilde hε i).map _

/-- The de Rham period map after a forward Frobenius iterate, extended across μ. -/
def muPeriodMap (i : ℕ) : Localization.Away (mu p ε) →+* BDeRham R p :=
  IsLocalization.Away.lift (mu p ε)
    (g := (algebraMap (WittVector p (PreTilt R p)) (BDeRham R p)).comp
      ((WittVector.frobeniusEquiv p (PreTilt R p) : _ →+* _) ^ i))
    (by rw [RingHom.comp_apply, RingHom.coe_pow]; exact isUnit_iterate_mu_deRham hε hker i)

@[simp]
theorem muPeriodMap_algebraMap (i : ℕ) (a : WittVector p (PreTilt R p)) :
    muPeriodMap hε hker i (algebraMap _ (Localization.Away (mu p ε)) a) =
      algebraMap (BDeRhamPlus R p) (BDeRham R p)
        (toBDeRhamPlus R p ((WittVector.frobeniusEquiv p (PreTilt R p))^[i] a)) := by
  rw [muPeriodMap, IsLocalization.Away.lift_eq, RingHom.comp_apply, RingHom.coe_pow,
    BDeRham.algebraMap_ainf_apply]
  rfl

omit [CharZero C] [IsAlgClosed C] in
private theorem theta_eq_zero_of_period_dvd {a b : WittVector p (PreTilt R p)}
    (hp : (p : R) ≠ 0) (ha : WittVector.fontaineTheta R p a = 0)
    (hd : toBDeRhamPlus R p a ∣ toBDeRhamPlus R p b) :
    WittVector.fontaineTheta R p b = 0 := by
  obtain ⟨c, hc⟩ := hd
  have he := congrArg (fontaineThetaBDeRhamPlus R p) hc
  rw [map_mul, fontaineThetaBDeRhamPlus_toBDeRhamPlus, fontaineThetaBDeRhamPlus_toBDeRhamPlus,
    ha, map_zero, zero_mul] at he
  apply IsLocalization.injective (Localization.Away (p : R))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp))
  rwa [map_zero]

/-- The integral Witt ring is the intersection of the inverse images of the de Rham
valuation ring under all forward period maps on the μ-localization. -/
theorem mem_range_iff_forall_muPeriodMap
    (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
    (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p)
    (x : Localization.Away (mu p ε)) :
    x ∈ Set.range (algebraMap (WittVector p (PreTilt R p)) (Localization.Away (mu p ε))) ↔
      ∀ i, muPeriodMap (ε.untilt_eq_one_of_isPrimitiveRoot hζ) hker i x ∈
        Set.range (algebraMap (BDeRhamPlus R p) (BDeRham R p)) := by
  have := bDeRham_isFractionRing p C R
  refine mem_range_localization_iff_forall (mu p ε)
    (fun i ↦ (toBDeRhamPlus R p).comp ((WittVector.frobeniusEquiv p (PreTilt R p) : _ →+* _) ^ i))
    _ (IsFractionRing.injective _ _) _ ?_ ?_ x
  · intro i a
    rw [muPeriodMap_algebraMap, RingHom.comp_apply, RingHom.coe_pow]
    rfl
  intro a ha
  apply PreTilt.mu_dvd_of_forall_fontaineTheta_iterate_eq_zero_of_forall_exists_dvd_pow
    hR ε hker hζ
  intro i
  have hi := ha i
  simp only [RingHom.comp_apply, RingHom.coe_pow] at hi
  exact theta_eq_zero_of_period_dvd hζ.neZero'.out
    (PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε
      (ε.untilt_eq_one_of_isPrimitiveRoot hζ) i) hi

end Perfectoid
end TauCeti
