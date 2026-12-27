/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import Mathlib.Algebra.DirectSum.Algebra

/-!
# Integer grading of a direct sum algebra

The summands of a direct sum algebra form an internal grading. For
natural-number indices this yields an integer grading by extension by
zero, suitable for working with differential graded algebras.
-/

public noncomputable section

open scoped DirectSum

namespace DirectSum

section Grading

variable {ι : Type*} [AddMonoid ι] [DecidableEq ι] (R : Type*) [CommSemiring R]
  (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [GSemiring M] [GAlgebra R M]

/-- The canonical internal grading of an external direct sum algebra. -/
instance gradedAlgebraSummand : GradedAlgebra (summand R M) where
  toDecomposition := instDecompositionSummand
  one_mem := of_mem_summand 0 _
  mul_mem i j x y hx hy := by
    obtain ⟨a, rfl⟩ := mem_summand.mp hx
    obtain ⟨b, rfl⟩ := mem_summand.mp hy
    rw [of_mul_of]
    exact of_mem_summand _ _

end Grading

variable (R : Type*) [CommSemiring R] (M : ℕ → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- The integer grading with zero negative summands. -/
@[expose] def integerGrading : ℤ → Submodule R (⨁ i, M i) :=
  TauCeti.Graded.extendByZero (summand R M)

instance [GSemiring M] [GAlgebra R M] : GradedAlgebra (integerGrading R M) :=
  TauCeti.Graded.gradedAlgebraExtendByZero (summand R M)

@[simp] theorem integerGrading_natCast (i : ℕ) :
    integerGrading R M (i : ℤ) = summand R M i :=
  TauCeti.Graded.extendByZero_natCast _ _

theorem integerGrading_of_neg {i : ℤ} (hi : i < 0) : integerGrading R M i = ⊥ :=
  TauCeti.Graded.extendByZero_of_neg _ hi

theorem of_mem_integerGrading (i : ℕ) (x : M i) :
    of M i x ∈ integerGrading R M (i : ℤ) := by
  rw [integerGrading_natCast]
  exact of_mem_summand i x

/-- A nonzero homogeneous element has nonnegative degree and comes from a summand. -/
theorem exists_of_mem_integerGrading {i : ℤ} {x : ⨁ n, M n}
    (hx : x ∈ integerGrading R M i) (hne : x ≠ 0) :
    ∃ (n : ℕ) (a : M n), (n : ℤ) = i ∧ of M n a = x := by
  have hi : 0 ≤ i := by
    by_contra! h
    rw [integerGrading_of_neg R M h, Submodule.mem_bot] at hx
    exact hne hx
  lift i to ℕ using hi
  rw [integerGrading_natCast, mem_summand] at hx
  exact ⟨i, hx.choose, rfl, hx.choose_spec⟩

end DirectSum
