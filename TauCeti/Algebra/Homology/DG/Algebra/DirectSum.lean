/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.IntegerGrading
public import TauCeti.Algebra.DirectSum.Shift
public import TauCeti.Algebra.Homology.DG.Algebra.Defs

/-!
# A differential graded algebra on a direct sum

For a nonnegatively graded algebra, a family of differentials on the
graded pieces defines a differential graded algebra if the composites
vanish and the signed product rule holds on homogeneous pairs. We state
the product identity in the direct sum to avoid transports of degrees.
-/

public noncomputable section

open scoped DirectSum

namespace DirectSum

theorem shiftLinearMap_of {R ι : Type*} [Semiring R] [DecidableEq ι] [Add ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (s : ι)
    (f : ∀ i, M i →ₗ[R] M (i + s)) (i : ι) (x : M i) :
    shiftLinearMap s f (of M i x) = of M (i + s) (f i x) :=
  shiftLinearMap_lof s f i x

variable {R : Type*} [CommRing R] {M : ℕ → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (d : ∀ i, M i →ₗ[R] M (i + 1))

theorem shiftLinearMap_one_mem {p : ℤ} {x : ⨁ i, M i} (hx : x ∈ integerGrading R M p) :
    shiftLinearMap 1 d x ∈ integerGrading R M (p + 1) := by
  by_cases h : x = 0
  · rw [h, map_zero]
    exact zero_mem _
  obtain ⟨i, a, rfl, rfl⟩ := exists_of_mem_integerGrading _ _ hx h
  rw [shiftLinearMap_of]
  exact of_mem_integerGrading R M (i + 1) _

theorem shiftLinearMap_one_sq_zero (hd : ∀ i (x : M i), d (i + 1) (d i x) = 0)
    (x : ⨁ i, M i) : shiftLinearMap 1 d (shiftLinearMap 1 d x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a => rw [shiftLinearMap_of, shiftLinearMap_of, hd, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

variable [GRing M] [GAlgebra R M]

/-- Check the differential graded algebra axioms on the individual pieces. -/
theorem isDGAlgebra_shiftLinearMap (hd : ∀ i (x : M i), d (i + 1) (d i x) = 0)
    (hm : ∀ i j (x : M i) (y : M j),
      of M (i + j + 1) (d (i + j) (GradedMonoid.GMul.mul x y)) =
        of M (i + 1) (d i x) * of M j y +
          (-1 : ℤ) ^ i • (of M i x * of M (j + 1) (d j y))) :
    TauCeti.IsDGAlgebra (integerGrading R M) (shiftLinearMap 1 d) where
  map_mem := fun hx ↦ shiftLinearMap_one_mem d hx
  sq_zero := shiftLinearMap_one_sq_zero d hd
  leibniz {p} {x} hx y := by
    by_cases h : x = 0
    · simp [h]
    obtain ⟨i, a, rfl, rfl⟩ := exists_of_mem_integerGrading _ _ hx h
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j b =>
      rw [of_mul_of, shiftLinearMap_of, shiftLinearMap_of, shiftLinearMap_of,
        Units.smul_def, Int.coe_negOnePow_natCast]
      exact hm i j a b
    | add y z hy hz =>
      rw [mul_add, map_add, hy, hz, map_add, mul_add, mul_add, smul_add, add_add_add_comm]

end DirectSum
