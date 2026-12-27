/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCyclotomic
public import TauCeti.RingTheory.Prismatic.Ainf
public import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular

/-!
# The cyclotomic orientation of the perfect prism

A primitive system on an integral perfectoid domain identifies the
prism ideal with the q-integer ideal and the resulting reduction with
the original domain.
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
local notation "J" => span {qInteger q p}

include hε in
theorem ker_theta_cyclotomicQ : RingHom.ker θ = J := by
  obtain ⟨g, _, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  exact ker_theta_eq_span_qInteger_cyclotomicQ hε hg

/-- The cyclotomic orientation on the existing perfect prism. -/
def cyclotomicOrientation : Prism.Orientation (Prism.ainf p A) :=
  ⟨qInteger q p, (Prism.ainf_ideal).trans (ker_theta_cyclotomicQ hε)⟩

@[simp]
theorem cyclotomicOrientation_gen : (cyclotomicOrientation hε).gen = qInteger q p := (rfl)

include hε in
/-- The cyclotomic prism is transversal, including at p = 2. -/
theorem isTransversal_cyclotomic : (Prism.ainf p A).IsTransversal := by
  rw [Prism.isTransversal_iff, Prism.ainf_ideal, ker_theta_cyclotomicQ hε,
    qInteger_cyclotomicQ]
  have h := mk_natCast_mem_nonZeroDivisors_quotient_span_xi p hε.ne_one
  rw [map_natCast] at h
  exact (isRegular_iff_mem_nonZeroDivisors.mpr h).left

/-- Fontaine reduction in the coordinates of the q-divided calculation. -/
def cyclotomicReduction : W ⧸ J ≃+* A :=
  (Ideal.quotEquivOfEq (ker_theta_cyclotomicQ hε).symm).trans
    (RingHom.quotientKerEquivOfSurjective surjective_fontaineTheta)

@[simp]
theorem cyclotomicReduction_mk (x : W) :
    cyclotomicReduction hε (Ideal.Quotient.mk J x) = θ x := by
  rw [cyclotomicReduction, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- All p-power roots specialize to primitive roots through the same reduction. -/
theorem isPrimitiveRoot_cyclotomicReduction (n : ℕ) :
    IsPrimitiveRoot (cyclotomicReduction hε (Ideal.Quotient.mk J ((Φ).symm^[n] q)))
      (p ^ (n + 1)) := by
  rw [cyclotomicReduction_mk]
  exact isPrimitiveRoot_theta_cyclotomicQ hε n

end TauCeti.Prismatic.Nygaard
