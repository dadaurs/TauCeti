/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AdicRoots
public import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Units

/-!
# Teichmüller root systems for the cyclotomic torus

For a perfect ring of characteristic p and a unit ε the inverse Frobenius
iterates of ε lift to compatible p-power roots of [ε]. Completeness for ε − 1
on the base implies completeness for (p, [ε] − 1) on Witt vectors.
-/

public noncomputable section

namespace PadicInt

open WittVector

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  (ε : Sˣ)

local notation "A" => WittVector p S

/-- The ideal (p, μ) defining the topology on the coefficient ring. -/
abbrev wittRootIdeal : Ideal A :=
  Ideal.span {(p : A), teichmuller p (ε : S) - 1}

omit [CharP S p] [PerfectRing S p] in
theorem wittRootIdeal_fg : (wittRootIdeal p ε).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

/-- The n-th Teichmüller root of the distinguished unit. -/
def wittRoot (n : ℕ) : Aˣ :=
  Units.map (teichmuller p)
    ((Units.map (_root_.frobeniusEquiv S p).symm.toMonoidHom)^[n] ε)

theorem wittRoot_apply (n : ℕ) :
    (wittRoot p ε n : A) =
      teichmuller p (((_root_.frobeniusEquiv S p).symm)^[n] (ε : S)) := by
  rw [wittRoot, Units.coe_map]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Units.coe_map, ih]
    rfl

theorem wittRoot_zero : (wittRoot p ε 0 : A) = teichmuller p (ε : S) :=
  wittRoot_apply p ε 0

theorem wittRoot_step (n : ℕ) : wittRoot p ε (n + 1) ^ p = wittRoot p ε n := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, wittRoot_apply, wittRoot_apply,
    Function.iterate_succ_apply', ← map_pow, ← map_pow, frobeniusEquiv_symm_pow]

/-- The compatible system used for the p-adic lattice action on the root tower. -/
def wittAdicRoots : AdicRoots p (wittRootIdeal p ε) where
  q := wittRoot p ε
  step := wittRoot_step p ε
  prime_mem := Ideal.subset_span (by simp)
  sub_mem := by rw [wittRoot_zero]; exact Ideal.subset_span (by simp)

theorem wittAdicRoots_q (n : ℕ) : (wittAdicRoots p ε).q n = wittRoot p ε n := (rfl)

theorem wittAdicRoots_zero : ((wittAdicRoots p ε).q 0 : A) = teichmuller p (ε : S) :=
  wittRoot_zero p ε

theorem wittAdicRoots_regular [IsDomain S] (hε : (ε : S) ≠ 1) :
    IsRegular (((wittAdicRoots p ε).q 0 : A) - 1) := by
  rw [wittAdicRoots_zero]
  apply IsRegular.of_ne_zero
  intro h
  exact hε (by simpa using congrArg (fun x : A ↦ x.coeff 0) (sub_eq_zero.mp h))

variable [IsAdicComplete (Ideal.span {(ε : S) - 1}) S]

instance wittRootIdeal_complete : IsAdicComplete (wittRootIdeal p ε) A := by
  refine isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := (ε : S) - 1) ?_ ?_
  · rw [(mem_span_p_iff_coeff_zero_eq_zero (p : A)).mp (Ideal.subset_span (Set.mem_singleton _))]
    exact dvd_zero _
  · simp [sub_coeff_zero]

end PadicInt
