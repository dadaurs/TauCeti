/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRootEvaluation
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BoundedTorsion
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The coordinate square of perfectoid algebras and their quotients

The ordinary coordinate square is a pushout. For sequences regular modulo
`p` in `p`-torsion-free complete rings, both quotient corners are still
`p`-complete. For integral perfectoid input rings the quotients also have
surjective Frobenius modulo `p`. The derived completed quotient calculation
is `Coordinate.rootQuotientIso`. These ring-theoretic properties precede
prismatic base change in Bhatt–Scholze, Proposition 12.8.
-/

public noncomputable section

open Ideal RingTheory.Sequence TauCeti.Perfectoid

universe u

namespace TauCeti.Prismatic.Nygaard

variable {A : Type*} [CommRing A] {r : A}

/-- Derived completeness passes to the quotient by finitely many scalars. -/
theorem complete_mod_list {X : Type*} [AddCommGroup X] [Module A X]
    (hc : IsDerivedComplete (span {r}) X) (xs : List A) :
    IsDerivedComplete (span {r}) (X ⧸ (ofList xs • ⊤ : Submodule A X)) := by
  induction xs generalizing X with
  | nil => exact hc.of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp)).symm
  | cons a xs ih =>
    exact (ih (complete_mod hc a)).of_linearEquiv
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner X a xs).symm

variable {p : ℕ}

/-- A `p`-torsion-free quotient by a finite list is classically complete. -/
theorem complete_quotient_of_regular_p [IsAdicComplete (span {(p : A)}) A]
    (xs : List A) (hp : IsSMulRegular (A ⧸ ofList xs) (p : A)) :
    IsAdicComplete (span {(p : A ⧸ ofList xs)}) (A ⧸ ofList xs) := by
  have h := complete_mod_list (X := A) (r := (p : A)) IsDerivedComplete.of_isAdicComplete xs
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  apply (IsAdicComplete.span_natCast_iff (R := A) p).mp
  apply h.isAdicComplete_span_singleton_of_bounded_torsion (k := 0)
  intro x hx
  rw [pow_one] at hx
  rw [pow_zero, one_smul]
  exact hp (hx.trans (smul_zero _).symm)

/-- For a complete `p`-torsion-free ring it suffices to check regularity
of the sequence after reduction modulo `p`. -/
theorem complete_quotient_of_regular_mod [IsAdicComplete (span {(p : A)}) A]
    (hp : IsSMulRegular A (p : A)) (xs : List A)
    (hx : IsWeaklyRegular (QuotSMulTop (p : A) A) xs) :
    IsAdicComplete (span {(p : A ⧸ ofList xs)}) (A ⧸ ofList xs) := by
  have h := ((isWeaklyRegular_append_iff A xs _).mp
    (regular_sequence_of_regular_mod IsDerivedComplete.of_isAdicComplete hp xs hx)).2
  rw [isWeaklyRegular_singleton_iff, Ideal.smul_eq_mul, Ideal.mul_top] at h
  exact complete_quotient_of_regular_p xs h

/-- A quotient of an integral perfectoid ring has surjective Frobenius
modulo `p`, independently of regularity. -/
theorem quotient_surjective_pow_mod [Fact p.Prime] [IsIntegralPerfectoid p A] (K : Ideal A) :
    Function.Surjective fun z : (A ⧸ K) ⧸ span {(p : A ⧸ K)} ↦ z ^ p := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p) x
  refine ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk K y), Eq.symm ?_⟩
  dsimp only
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub, mem_span_singleton]
  simpa only [map_natCast] using map_dvd (Ideal.Quotient.mk K) hy

namespace Coordinate

variable {R T : Type u} [CommRing R] [CommRing T] {ι : Type} [DecidableEq ι]

/-- The completed root ring modulo a list of distinct coordinates is
`p`-adically complete when the coefficient ring has no `p`-torsion. -/
theorem rootQuotient_complete [NeZero p] (hp : IsSMulRegular R (p : R))
    (l : List ι) (hl : l.Nodup) :
    IsAdicComplete (span {(p : rootRing p R ι ⧸ ofList (l.map fun i ↦ root R p i 0))})
      (rootRing p R ι ⧸ ofList (l.map fun i ↦ root R p i 0)) :=
  complete_quotient_of_regular_p _ (rootQuotient_regular_p hp l hl)

/-- The quotient by the original coordinates has surjective Frobenius
on its special fibre when the coefficients are integral perfectoid. -/
theorem rootQuotient_surjective_pow_mod [Fact p.Prime] [IsIntegralPerfectoid p R]
    (hp : IsSMulRegular R (p : R)) (l : List ι) :
    let S := rootRing p R ι ⧸ ofList (l.map fun i ↦ root R p i 0)
    Function.Surjective fun z : S ⧸ span {(p : S)} ↦ z ^ p := by
  have := rootRing_perfectoid hp ι
  exact quotient_surjective_pow_mod _

variable [NeZero p] [Fintype ι] [Algebra R T] [IsAdicComplete (span {(p : T)}) T]
  (v : ι → Perfection T p) (l : List ι)

local notation "K" => ofList (l.map fun i ↦ root R p i 0)
local notation "L" => ofList (l.map fun i ↦ Subtype.val (v i) 0)

/-- Universal property of the ordinary pushout along evaluation. -/
theorem quotient_pushout {D : Type*} [CommRing D] (g : rootRing p R ι ⧸ K →+* D)
    (h : T →+* D) (he : g.comp (Ideal.Quotient.mk K) = h.comp (evaluate R v)) :
    ∃! u : T ⧸ L →+* D, u.comp (evaluateQuotient R v l) = g ∧
      u.comp (Ideal.Quotient.mk L) = h := by
  have hL : L ≤ RingHom.ker h := by
    rw [← map_rootIdeal (R := R) v l, Ideal.map_le_iff_le_comap]
    intro x hx
    change h (evaluate R v x) = 0
    rw [← RingHom.comp_apply, ← he, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  refine ⟨Ideal.Quotient.lift _ h (fun _ hx ↦ hL hx), ⟨?_, rfl⟩, ?_⟩
  · apply Ideal.Quotient.ringHom_ext
    exact he.symm
  · intro u hu
    exact Ideal.Quotient.ringHom_ext hu.2

end Coordinate

end TauCeti.Prismatic.Nygaard
