/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.LatticePair
public import TauCeti.RingTheory.Perfectoid.BDeRham.Logarithm

/-!
# Cyclotomic periods and de Rham lines

The periods μ and ξ differ by the integral unit φ⁻¹(μ) in the de Rham period
ring. Consequently their powers define the same lattice for every integer
exponent, including the negative exponents occurring in the twist comparison.
-/

public section

noncomputable section

open Ideal (span)
open scoped BDeRham TensorProduct

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {ε : PreTilt R p} (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})

/-- The cyclotomic period μ as a unit of the de Rham period field. -/
def muDeRhamUnit : (BDeRham R p)ˣ :=
  (PreTilt.isUnit_algebraMap_toBDeRhamPlus_mu
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hker
    (maximalIdeal_bDeRhamPlus_of_isAlgClosed p C R)).unit

/-- The generator ξ of Fontaine's kernel as a unit of the de Rham period field. -/
def xiDeRhamUnit : (BDeRham R p)ˣ :=
  (isUnit_algebraMap_toBDeRhamPlus R p hker).unit

@[simp]
theorem coe_muDeRhamUnit :
    (muDeRhamUnit hker : BDeRham R p) =
      algebraMap (WittVector p (PreTilt R p)) (BDeRham R p) (mu p ε) :=
  (BDeRham.algebraMap_ainf_apply _).symm

omit [CharZero C] [IsAlgClosed C] in
@[simp]
theorem coe_xiDeRhamUnit :
    (xiDeRhamUnit hker : BDeRham R p) =
      algebraMap (WittVector p (PreTilt R p)) (BDeRham R p) (xi p ε) :=
  (BDeRham.algebraMap_ainf_apply _).symm

/-- The ratio of the two periods comes from a unit of the integral period ring. -/
theorem exists_unit_mul_xiDeRhamUnit :
    ∃ a : (BDeRhamPlus R p)ˣ,
      Units.map (algebraMap (BDeRhamPlus R p) (BDeRham R p)).toMonoidHom a *
        xiDeRhamUnit hker = muDeRhamUnit hker := by
  have hp : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu := PreTilt.isUnit_toBDeRhamPlus_frobeniusEquiv_symm_mu ε hp
    (maximalIdeal_bDeRhamPlus_of_isAlgClosed p C R)
    (PreTilt.untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker)
  refine ⟨hu.unit, Units.ext ?_⟩
  rw [Units.val_mul, coe_muDeRhamUnit, coe_xiDeRhamUnit, mul_comm]
  conv_rhs => rw [mu_eq_xi_mul_frobeniusEquiv_symm, map_mul]
  rfl

/-- The rank-one lattices in the two period coordinates coincide, also for
negative exponents. -/
theorem span_muDeRhamUnit_zpow_eq (n : ℤ) :
    Submodule.span (BDeRhamPlus R p)
        {(↑(muDeRhamUnit hker ^ n) : BDeRham R p) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])} =
      Submodule.span (BDeRhamPlus R p)
        {(↑(xiDeRhamUnit hker ^ n) : BDeRham R p) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])} := by
  obtain ⟨a, ha⟩ := exists_unit_mul_xiDeRhamUnit hker
  symm
  apply (LatticePair.lattice_line_eq_iff ℤ_[p] (BDeRhamPlus R p)
    (xiDeRhamUnit hker ^ n) (muDeRhamUnit hker ^ n)).mpr
  refine ⟨a ^ n, ?_⟩
  have he := congrArg (fun u : (BDeRham R p)ˣ ↦ u ^ n) ha
  rw [mul_zpow, ← map_zpow] at he
  exact congrArg Units.val he

end TauCeti.Perfectoid
