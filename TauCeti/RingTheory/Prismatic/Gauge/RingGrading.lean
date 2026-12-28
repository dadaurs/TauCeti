/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingBasis
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The integer grading of the gauge chart

The `i`-th homogeneous part has a single basis vector. In particular
the indexing is by internal degree, the negative of the filtration index.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

variable (W : Type*) [CommRing W] (p : ℕ)

/-- The homogeneous submodule of internal degree `i`. -/
def piece (i : ℤ) : Submodule W (ReesRing W p) :=
  Submodule.span W {monomial W p i}

theorem mem_piece_iff (i : ℤ) (x : ReesRing W p) :
    x ∈ piece W p i ↔ ∃ a : W, a • monomial W p i = x :=
  Submodule.mem_span_singleton

theorem monomial_mem_piece (i : ℤ) : monomial W p i ∈ piece W p i :=
  (mem_piece_iff W p i _).mpr ⟨1, one_smul _ _⟩

theorem t_mem_piece : t W p ∈ piece W p 1 := by
  simpa using monomial_mem_piece W p 1

theorem u_mem_piece : u W p ∈ piece W p (-1) := by
  simpa using monomial_mem_piece W p (-1)

/-- The normal monomial of degree `i` trivializes that homogeneous component. -/
def pieceEquiv (i : ℤ) : W ≃ₗ[W] piece W p i :=
  LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton W _ (monomial W p i)).codRestrict (piece W p i)
      (fun a ↦ (piece W p i).smul_mem a (monomial_mem_piece W p i))) (by
        refine ⟨fun a b h ↦ smul_monomial_injective W p i (congrArg Subtype.val h), ?_⟩
        intro x
        obtain ⟨a, ha⟩ := (mem_piece_iff W p i _).mp x.property
        exact ⟨a, Subtype.ext ha⟩)

theorem pieceEquiv_apply (i : ℤ) (a : W) :
    (pieceEquiv W p i a : ReesRing W p) = a • monomial W p i := by rfl

theorem isInternal_piece : DirectSum.IsInternal (piece W p) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · unfold piece
    simpa only [basis_apply] using
      (basis W p).linearIndependent.iSupIndep_span_singleton
  · unfold piece
    rw [← Submodule.span_range_eq_iSup, span_monomial]

instance : GradedAlgebra (piece W p) := by
  letI : SetLike.GradedMonoid (piece W p) := {
    one_mem := by simpa using monomial_mem_piece W p 0
    mul_mem := by
      intro i j x y hx hy
      obtain ⟨a, rfl⟩ := (mem_piece_iff W p i x).mp hx
      obtain ⟨b, rfl⟩ := (mem_piece_iff W p j y).mp hy
      rw [smul_mul_assoc, mul_smul_comm, monomial_mul, smul_smul, smul_smul]
      exact (mem_piece_iff W p _ _).mpr ⟨_, rfl⟩ }
  exact (isInternal_piece W p).gradedAlgebra

open DirectSum

/-- The actual grading projector extracts a single coefficient of the normal form. -/
theorem decompose_piece (z : ReesRing W p) (j : ℤ) :
    (decompose (piece W p) z j : ReesRing W p) = read W p z j • monomial W p j := by
  induction z using monomial_induction W p with
  | term a i =>
    have hm := (piece W p i).smul_mem a (monomial_mem_piece W p i)
    by_cases h : i = j
    · subst i
      rw [decompose_of_mem_same _ hm]
      simp
    · rw [decompose_of_mem_ne _ hm h]
      simp [h]
  | add x y hx hy =>
    rw [decompose_add, map_add, _root_.add_apply (read W p x) (read W p y),
      add_smul, ← hx, ← hy]
    rfl

end TauCeti.Prismatic.Gauge
