/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightedFibre
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Recognition by generation after inverting the residue characteristic

A saturated closed submodule is determined by a dense set of
generators after clearing natural denominators. The filtration version
uses generators of successive quotients, so relations in the ambient
ring only need to hold modulo the preceding step.
-/

public noncomputable section

open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  {p : ℕ} [Fact p.Prime] (hp : (p : A) ∈ Ring.jacobson A)
  (M : Submodule A V) (hr : IsSMulRegular (V ⧸ M) (p : A))

include hp hr in
/-- In a saturated submodule, one can clear all natural denominators. -/
theorem mem_of_natCast_smul_mem {x : V} {n : ℕ} (hn : n ≠ 0) (hx : (n : A) • x ∈ M) :
    x ∈ M := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hk : k ≠ 0 := right_ne_zero_of_mul hn
      refine ih k (by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
          (Fact.out : p.Prime).one_lt (Nat.pos_of_ne_zero hk)) hk ?_
      rw [Nat.cast_mul, mul_smul] at hx
      apply (Submodule.Quotient.mk_eq_zero M).mp
      apply hr
      dsimp only
      rw [smul_zero, ← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero M).mpr hx
    · have hu := Ring.isUnit_natCast_of_coprime_of_mem_jacobson hp
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd)
      obtain ⟨u, hu⟩ := hu
      rw [← hu] at hx
      have hm := M.smul_mem (↑u⁻¹ : A) hx
      rwa [← mul_smul, Units.inv_mul, one_smul] at hm

variable (W : ℕ → Submodule A V) (x : ℕ → V)

/-- Generation of each successive quotient after clearing natural denominators.
For instance `x n` can be an ordinary power of a degree-one class in
a divided power algebra. -/
structure GeneratesAfterInverting : Prop where
  mem : ∀ n, x n ∈ W n
  zero : ∀ y ∈ W 0, ∃ m : ℕ, m ≠ 0 ∧ (m : A) • y ∈ Submodule.span A {x 0}
  succ : ∀ n, ∀ y ∈ W (n + 1), ∃ m : ℕ, m ≠ 0 ∧
    (m : A) • y ∈ W n ⊔ Submodule.span A {x (n + 1)}

variable {W x} {D : ℕ → Submodule A V}

include hp in
/-- To compare successive extensions it suffices to compare the generators
and prove saturation of the target steps. -/
theorem GeneratesAfterInverting.le (hg : GeneratesAfterInverting W x)
    (hD : Monotone D) (hreg : ∀ n, IsSMulRegular (V ⧸ D n) (p : A))
    (hx : ∀ n, x n ∈ D n) (n : ℕ) : W n ≤ D n := by
  induction n with
  | zero =>
    intro y hy
    obtain ⟨m, hm, hz⟩ := hg.zero y hy
    exact mem_of_natCast_smul_mem hp _ (hreg 0) hm
      (((Submodule.span_singleton_le_iff_mem _ _).mpr (hx 0)) hz)
  | succ n ih =>
    intro y hy
    obtain ⟨m, hm, hz⟩ := hg.succ n y hy
    exact mem_of_natCast_smul_mem hp _ (hreg _) hm
      ((sup_le (ih.trans (hD n.le_succ))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hx _))) hz)

/-- A cyclic associated grade and the divided-power identity modulo the
previous step give a generator after clearing the factorial. -/
theorem GeneratesAfterInverting.of_divided (hx : ∀ n, x n ∈ W n)
    (hzero : W 0 ≤ Submodule.span A {x 0}) (g : ℕ → V)
    (hgen : ∀ n, W (n + 1) ≤ W n ⊔ Submodule.span A {g n})
    (hpow : ∀ n, ((n + 1).factorial : A) • g n - x (n + 1) ∈ W n) :
    GeneratesAfterInverting W x := by
  refine ⟨hx, fun y hy ↦ ⟨1, one_ne_zero, by simpa using hzero hy⟩, ?_⟩
  intro n y hy
  refine ⟨(n + 1).factorial, Nat.factorial_ne_zero _, ?_⟩
  have hl : ((n + 1).factorial : A) • g n ∈ W n ⊔ Submodule.span A {x (n + 1)} :=
    Submodule.mem_sup.mpr ⟨_, hpow n, _, Submodule.mem_span_singleton_self _,
      sub_add_cancel _ _⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hgen n hy)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [smul_add, smul_comm _ c]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ((W n).smul_mem _ ha))
    (Submodule.smul_mem _ c hl)

end TauCeti.Prismatic.Nygaard
