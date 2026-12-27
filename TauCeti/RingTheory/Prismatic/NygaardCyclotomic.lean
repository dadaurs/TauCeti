/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.PowerSeries
import TauCeti.RingTheory.AdicCompletion.Sup

/-!
# Cyclotomic coefficients for the q-divided Nygaard calculation

For a primitive system of p-power roots of unity ε, use q = [ε^(1/p)].
Its p-th q-integer is the unshifted period ξ. Consequently reduction
uses Fontaine's original θ, and the inverse Frobenius translates of q
give the prescribed primitive roots under θ.
-/

public noncomputable section

open Ideal WittVector TauCeti.Perfectoid

namespace TauCeti.Prismatic.Nygaard

open QCrys

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- Teichmüller parameter whose p-th q-integer is the period ξ. -/
def cyclotomicQ (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
    (ε : S) : WittVector p S :=
  teichmuller p ((_root_.frobeniusEquiv S p).symm ε)

theorem qInteger_cyclotomicQ (ε : S) : qInteger (cyclotomicQ p ε) p = xi p ε := by
  rw [qInteger_eq_sum, xi_eq, cyclotomicQ]

theorem frobenius_cyclotomicQ (ε : S) :
    WittVector.frobeniusEquiv p S (cyclotomicQ p ε) = cyclotomicQ p ε ^ p := by
  change WittVector.frobenius (cyclotomicQ p ε) = _
  rw [cyclotomicQ, frobenius_teichmuller]

theorem delta_cyclotomicQ (ε : S) : DeltaRing.delta p (cyclotomicQ p ε) = 0 := by
  simp [cyclotomicQ]

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {ε : PreTilt A p}

local notation "W" => WittVector p (PreTilt A p)
local notation "q" => cyclotomicQ p ε
local notation "θ" => WittVector.fontaineTheta A p
local notation "Φ" => WittVector.frobeniusEquiv p (PreTilt A p)

/-- The n-th inverse Frobenius translate specializes to the chosen
primitive root of order p^(n+1). -/
theorem theta_cyclotomicQ (n : ℕ) :
    θ ((Φ).symm^[n] q) = ((_root_.frobeniusEquiv (PreTilt A p) p).symm^[n + 1] ε).untilt := by
  have h : (Φ).symm^[n] q =
      teichmuller p ((_root_.frobeniusEquiv (PreTilt A p) p).symm^[n + 1] ε) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, frobeniusEquiv_symm_teichmuller,
        Function.iterate_succ_apply' _ (n + 1)]
  rw [h, fontaineTheta_teichmuller]

variable (hε : PreTilt.IsPrimitiveRootSystem ε)

include hε

theorem isPrimitiveRoot_theta_cyclotomicQ (n : ℕ) :
    IsPrimitiveRoot (θ ((Φ).symm^[n] q)) (p ^ (n + 1)) := by
  rw [theta_cyclotomicQ]
  exact hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm _

/-- Completeness for the ideal used to construct the divided power model. -/
theorem isAdicComplete_cyclotomicQ : IsAdicComplete (span {(p : W), qInteger q p}) W := by
  have h : IsAdicComplete (span {(p : W), q - 1}) W := by
    simpa only [mu_eq, Function.iterate_one, cyclotomicQ] using hε.isAdicComplete_span_natCast_mu 1
  apply IsAdicComplete.of_fg_le (I := span {(p : W), q - 1}) (Submodule.fg_span (Set.toFinite _))
  change span {(p : W), qInteger q p} ≤ span {(p : W), q - 1}
  rw [span_insert, span_insert (x := (p : W)) (s := {q - 1})]
  refine sup_le le_sup_left ((span_singleton_le_iff_mem _).mpr ?_)
  have hq := mem_span_singleton.mpr (sub_one_dvd_qInteger_sub_natCast q p)
  rw [← sub_add_cancel (qInteger q p) (p : W)]
  exact add_mem (mem_sup_right hq) (mem_sup_left (mem_span_singleton_self _))

variable [IsDomain A]

theorem isRegular_qInteger_cyclotomicQ : IsRegular (qInteger q p) := by
  rw [qInteger_cyclotomicQ, isRegular_iff_ne_zero]
  intro h
  apply mu_ne_zero p hε.ne_one
  rw [mu_eq_xi_mul_frobeniusEquiv_symm, h, zero_mul]

/-- With principal Fontaine kernel, reduction modulo the q-integer is reduction by θ. -/
theorem ker_theta_eq_span_qInteger_cyclotomicQ {ξ : W} (hξ : RingHom.ker θ = span {ξ}) :
    RingHom.ker θ = span {qInteger q p} := by
  rw [qInteger_cyclotomicQ]
  exact hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ

end TauCeti.Prismatic.Nygaard
