/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.RingTheory.Prismatic.NygaardCyclotomicPrism

/-!
# The graded comparison on the cyclotomic coefficient prism

Here Frobenius is invertible. The inverse image of ξ thus gives a
generator in every grade by taking its powers. These formulas apply
to the perfect coefficient prism before adjoining divided powers.
-/

public noncomputable section

open Ideal TauCeti.Perfectoid

namespace TauCeti.Prismatic.Nygaard

open QCrys IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A]
  [IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
  {ε : PreTilt A p} (hε : PreTilt.IsPrimitiveRootSystem ε)

local notation "W" => WittVector p (PreTilt A p)
local notation "q" => cyclotomicQ p ε
local notation "θ" => WittVector.fontaineTheta A p
local notation "Φ" => WittVector.frobeniusEquiv p (PreTilt A p)
local notation "φ" => RingEquiv.toRingHom (Φ)
local notation "d" => qInteger q p
local notation "e" => RingEquiv.symm (Φ) d
local notation "J" => span {d}
local notation "N" => fil φ J
local notation "G" => gr φ J
local notation "π" => Ideal.Quotient.mk J

include hε in
/-- On the coefficient prism the generator has its parameter shifted by one root. -/
theorem fil_ainf_cyclotomic (n : ℕ) :
    fil φ (Prism.ainf p A).ideal n = span {qInteger ((Φ).symm q) p ^ n} := by
  rw [(cyclotomicOrientation hε).ideal_eq, cyclotomicOrientation_gen]
  refine fil_span_singleton_of_ringEquiv (Φ) ?_ n
  change (Φ).toRingHom (qInteger ((Φ).symm q) p) = _
  rw [map_qInteger, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]

include hε in
theorem ker_theta_frobenius_cyclotomic : RingHom.ker ((θ).comp φ) = N 1 := by
  rw [← RingHom.comap_ker, ker_theta_cyclotomicQ hε, fil_one]

/-- The first Nygaard quotient specializes via θ after Frobenius. -/
def cyclotomicFirstQuotient : W ⧸ N 1 ≃+* A :=
  (Ideal.quotEquivOfEq (ker_theta_frobenius_cyclotomic hε).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta.comp (Φ).surjective))

@[simp]
theorem cyclotomicFirstQuotient_mk (x : W) :
    cyclotomicFirstQuotient hε (Ideal.Quotient.mk (N 1) x) = θ (Φ x) := by
  rw [cyclotomicFirstQuotient, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

variable (ε) in
/-- Coordinate representative of a homogeneous element on the coefficient prism. -/
def cyclotomicClass (n : ℕ) (x : W) : G n :=
  Submodule.Quotient.mk (⟨e ^ n * x, by
    rw [mem_fil_iff, span_singleton_pow, mem_span_singleton, map_mul, map_pow,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact dvd_mul_right _ _⟩ : N n)

local notation "F" => grDividedFrobenius φ (isRegular_qInteger_cyclotomicQ hε)

theorem grDividedFrobenius_cyclotomicClass (n : ℕ) (x : W) :
    F n (cyclotomicClass ε n x) = π (Φ x) := by
  rw [cyclotomicClass, grDividedFrobenius_mk]
  apply congrArg (Ideal.Quotient.mk _)
  rw [dividedFrobenius_eq_iff]
  simp only [map_mul, map_pow, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]

/-- Divided Frobenius is onto on this perfect coefficient prism. -/
theorem bijective_grDividedFrobenius_cyclotomic (n : ℕ) : Function.Bijective (F n) := by
  refine ⟨grDividedFrobenius_injective _ _ _, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨cyclotomicClass ε n ((Φ).symm x), by
    rw [grDividedFrobenius_cyclotomicClass hε, RingEquiv.apply_symm_apply]⟩

/-- The coefficient comparison is additive with scalar action through θ ∘ φ. -/
def cyclotomicGr (n : ℕ) : G n ≃+ A :=
  (AddEquiv.ofBijective (F n).toAddMonoidHom (bijective_grDividedFrobenius_cyclotomic hε n)).trans
    (cyclotomicReduction hε).toAddEquiv

theorem cyclotomicGr_apply (n : ℕ) (x : G n) :
    cyclotomicGr hε n x = cyclotomicReduction hε (F n x) := (rfl)

theorem cyclotomicGr_smul (n : ℕ) (a : W) (x : G n) :
    cyclotomicGr hε n (a • x) = θ (Φ a) * cyclotomicGr hε n x := by
  rw [cyclotomicGr_apply, cyclotomicGr_apply, map_smulₛₗ]
  change cyclotomicReduction hε (π (Φ a) * _) = _
  rw [map_mul, cyclotomicReduction_mk]

@[simp]
theorem cyclotomicGr_class (n : ℕ) (x : W) :
    cyclotomicGr hε n (cyclotomicClass ε n x) =
      cyclotomicFirstQuotient hε (Ideal.Quotient.mk (N 1) x) := by
  rw [cyclotomicGr_apply, grDividedFrobenius_cyclotomicClass hε, cyclotomicReduction_mk,
    cyclotomicFirstQuotient_mk]

end TauCeti.Prismatic.Nygaard
