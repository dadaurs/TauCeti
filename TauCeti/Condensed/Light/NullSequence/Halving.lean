/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.NullSequence.Families

import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import TauCeti.Condensed.Light.Basic

/-!
# Repeating the terms of a null sequence twice

The map `k ↦ ⌊k/2⌋` of `ℕ∪{∞}` induces an operation on null sequences in a light condensed module,
which sends `(xₖ)ₖ` to `(x₀, x₀, x₁, x₁, …)`. We define it as a transformation
`TauCeti.nullDouble R` of the internal Hom out of `nullSeq R`, and prove its relations with the shift
and with the evaluation at the index `0`.

We also construct the coefficients that make use of it. If `R` is a quotient of `ℤ`, there are
functions `tₖ : R → R` with `t₀(r) = r`, such that `tₖ(r) = 0` for `k` large in terms of `r`, and such
that `tₖ` is additive and satisfies `2 tₖ₊₁ = t_⌊k/2⌋` up to finitely many errors, independent of
`k` (`TauCeti.exists_halving`). For `R = ℤ` one takes `tₖ(r) = r / 2 ^ ⌊log₂ (k + 1)⌋`, rounded
towards zero.
-/

public section

universe u

open CategoryTheory MonoidalCategory LightCondensed Opposite MonoidalClosed

namespace TauCeti

variable (R : Type u) [CommRing R]

/-- The operation on null sequences which repeats every term twice. -/
noncomputable def nullDouble : ihom (nullSeq R) ⟶ ihom (nullSeq R) :=
  pre (nullSeqMap R natHalf inftyPoint_comp_natHalf)

variable {R}

/-- The family of null sequences obtained by repeating every term twice. -/
lemma nullFamily_nullDouble {M : LightCondMod R} {S : LightProfinite.{u}}
    (x : ((ihom (nullSeq R)).obj M).obj.obj (op S)) :
    nullFamily (((nullDouble R).app M).hom.app (op S) x) =
      M.obj.map (natHalf ▷ S).op (nullFamily x) :=
  nullFamily_pre_nullSeqMap _ _ x

variable (R)

/-- Repeating every term twice and shifting twice is shifting once and repeating every term
twice. -/
lemma nullDouble_comp_pre_nullShift_comp_pre_nullShift :
    nullDouble R ≫ pre (nullShift R) ≫ pre (nullShift R) = pre (nullShift R) ≫ nullDouble R := by
  rw [nullDouble, ← pre_map, ← pre_map, ← pre_map, nullShift_def, nullSeqMap_comp, nullSeqMap_comp,
    nullSeqMap_comp]
  congr 2
  rw [Category.assoc, natShift_comp_natShift_comp_natHalf]

/-- Reindexing a null sequence by a map fixing the index `0` keeps the first term. -/
private lemma pre_nullSeqMap_comp_ihomCounit (φ : liftedSequence.{u} ⟶ liftedSequence.{u})
    (hφ : inftyPoint ≫ φ = inftyPoint) (hφ₀ : φ (sequencePoint 0) = sequencePoint 0) :
    pre (nullSeqMap R φ hφ) ≫ ihomCounit (nullSeq R) = ihomCounit (nullSeq R) := by
  ext M S x
  refine (ihomCounit_nullSeq_app (S := S.unop) _).trans
    (Eq.trans ?_ (ihomCounit_nullSeq_app (S := S.unop) x).symm)
  refine (congrArg _ (nullFamily_pre_nullSeqMap φ hφ (S := S.unop) x)).trans ?_
  rw [LightCondMod.map_map]
  refine congrArg (fun f : S.unop ⟶ _ ↦ M.obj.map f.op (nullFamily x))
    (ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  rw [ConcreteCategory.comp_apply, sequenceHead_apply, LightProfinite.whiskerRight_prodMk, hφ₀]

/-- Repeating every term twice keeps the first term. -/
lemma nullDouble_comp_ihomCounit :
    nullDouble R ≫ ihomCounit (nullSeq R) = ihomCounit (nullSeq R) :=
  pre_nullSeqMap_comp_ihomCounit R _ _ (natHalf_apply_sequencePoint 0)

/-- Repeating every term twice, the second term is also the first term of the null sequence. -/
lemma nullDouble_comp_pre_nullShift_comp_ihomCounit :
    nullDouble R ≫ pre (nullShift R) ≫ ihomCounit (nullSeq R) = ihomCounit (nullSeq R) := by
  rw [← Category.assoc, nullDouble, ← pre_map, nullShift_def, nullSeqMap_comp]
  refine pre_nullSeqMap_comp_ihomCounit R _ _ ?_
  rw [ConcreteCategory.comp_apply, natShift_apply_sequencePoint, natHalf_apply_sequencePoint]

section Coefficients

private lemma abs_le_of_mul_eq {d x y : ℤ} (hd : 0 < d) (h : d * x = y) (hy : |y| < 3 * d) :
    x ∈ Set.Icc (-3) 3 := by
  rw [abs_lt] at hy
  constructor <;> nlinarith

private lemma abs_tmod_lt (a : ℤ) {d : ℤ} (hd : 0 < d) : |a.tmod d| < d := by
  exact abs_lt.2 ⟨Int.lt_tmod_of_pos a hd, Int.tmod_lt_of_pos a hd⟩

private lemma tdiv_add_sub_mem {d : ℤ} (hd : 0 < d) (a b : ℤ) :
    (a + b).tdiv d - a.tdiv d - b.tdiv d ∈ Set.Icc (-3 : ℤ) 3 := by
  have h₁ := Int.mul_tdiv_add_tmod a d
  have h₂ := Int.mul_tdiv_add_tmod b d
  have h₃ := Int.mul_tdiv_add_tmod (a + b) d
  refine abs_le_of_mul_eq hd (y := a.tmod d + b.tmod d - (a + b).tmod d) (by linarith) ?_
  have h₄ := abs_lt.1 (abs_tmod_lt a hd)
  have h₅ := abs_lt.1 (abs_tmod_lt b hd)
  have h₆ := abs_lt.1 (abs_tmod_lt (a + b) hd)
  rw [abs_lt]
  constructor <;> linarith

private lemma tdiv_sub_two_mul_mem {d : ℤ} (hd : 0 < d) (a : ℤ) :
    a.tdiv d - 2 * a.tdiv (2 * d) ∈ Set.Icc (-3 : ℤ) 3 := by
  have h₁ := Int.mul_tdiv_add_tmod a d
  have h₂ := Int.mul_tdiv_add_tmod a (2 * d)
  refine abs_le_of_mul_eq hd (y := a.tmod (2 * d) - a.tmod d) (by linarith) ?_
  have h₄ := abs_lt.1 (abs_tmod_lt a hd)
  have h₅ := abs_lt.1 (abs_tmod_lt a (d := 2 * d) (by positivity))
  rw [abs_lt]
  constructor <;> linarith

private lemma finite_or_injective {R : Type*} [CommRing R]
    (hR : Function.Surjective (Int.cast : ℤ → R)) :
    Finite R ∨ Function.Injective (Int.cast : ℤ → R) := by
  obtain ⟨p, hp⟩ := CharP.exists R
  rcases p.eq_zero_or_pos with rfl | hp₀
  · have := CharP.charP_to_charZero R
    exact .inr Int.cast_injective
  · have : NeZero p := ⟨hp₀.ne'⟩
    exact .inl (Finite.of_surjective (f := ZMod.castHom dvd_rfl R) fun r ↦ by
      obtain ⟨n, rfl⟩ := hR r
      exact ⟨n, map_intCast _ n⟩)

/-- **Halving in a quotient of `ℤ`.** Let `R` be a quotient of `ℤ`. There are functions
`tₖ : R → R`, for `k ∈ ℕ`, with `t₀ = id`, such that `tₖ(r) = 0` for `k` large in terms of `r`, such
that `tₖ(a + b) - tₖ(a) - tₖ(b)` takes only finitely many values, and such that
`t_⌊k/2⌋(a) - 2 tₖ₊₁(a)` takes only finitely many values. -/
lemma exists_halving {R : Type*} [CommRing R] (hR : Function.Surjective (Int.cast : ℤ → R)) :
    ∃ (t : ℕ → R → R) (F : Finset R), (∀ r, t 0 r = r) ∧ (∀ r, ∃ K, ∀ k, K ≤ k → t k r = 0) ∧
      (∀ k a b, t k (a + b) - t k a - t k b ∈ F) ∧
      ∀ k a, t (k / 2) a - (t (k + 1) a + t (k + 1) a) ∈ F := by
  classical
  rcases finite_or_injective hR with h | h
  · have := Fintype.ofFinite R
    exact ⟨fun k r ↦ if k = 0 then r else 0, Finset.univ, fun r ↦ by simp,
      fun r ↦ ⟨1, fun k hk ↦ ite_eq_right (by omega)⟩, by simp, by simp⟩
  · let z := Function.surjInv hR
    have hz (r : R) : (z r : R) = r := Function.surjInv_eq hR r
    have hzadd (a b : R) : z (a + b) = z a + z b := h (by push_cast; rw [hz, hz, hz])
    refine ⟨fun k r ↦ ((z r).tdiv (2 ^ Nat.log 2 (k + 1)) : ℤ),
      (Finset.Icc (-3 : ℤ) 3).image Int.cast, fun r ↦ by simp [hz],
      fun r ↦ ⟨2 * (z r).natAbs, fun k hk ↦ ?_⟩, fun k a b ↦ ?_, fun k a ↦ ?_⟩
    · have h₁ := Nat.lt_pow_succ_log_self (b := 2) one_lt_two (k + 1)
      rw [pow_succ] at h₁
      have h₂ : (z r).tdiv (2 ^ Nat.log 2 (k + 1)) = 0 := by
        rw [← Int.natAbs_eq_zero, Int.natAbs_tdiv, Int.natAbs_pow]
        exact Nat.div_eq_of_lt (by omega : (z r).natAbs < 2 ^ Nat.log 2 (k + 1))
      exact (congrArg Int.cast h₂).trans Int.cast_zero
    · refine Finset.mem_image.2 ⟨_, Finset.mem_Icc.2 (tdiv_add_sub_mem
        (by positivity : (0 : ℤ) < 2 ^ Nat.log 2 (k + 1)) (z a) (z b)), ?_⟩
      simp only [hzadd]
      push_cast
      ring
    · refine Finset.mem_image.2 ⟨_, Finset.mem_Icc.2 (tdiv_sub_two_mul_mem
        (by positivity : (0 : ℤ) < 2 ^ Nat.log 2 (k / 2 + 1)) (z a)), ?_⟩
      have h₁ : Nat.log 2 (k + 1 + 1) = Nat.log 2 (k / 2 + 1) + 1 := by
        rw [Nat.log_of_one_lt_of_le one_lt_two (by omega)]
        congr 2
        omega
      simp only [h₁, pow_succ']
      push_cast
      ring

end Coefficients

end TauCeti
