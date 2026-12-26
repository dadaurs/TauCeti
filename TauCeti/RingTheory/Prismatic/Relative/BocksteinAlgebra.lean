/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.RingTheory.Prismatic.Relative.Graded

/-!
# The Bockstein differential graded algebra

Extend the grading of total Hodge–Tate cohomology by zero in negative degrees.
The oriented Bockstein makes this a differential graded algebra over the reduced base.
-/

public noncomputable section

open CategoryTheory HomologicalComplex
open scoped DirectSum

universe u v

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ : Type u}
  {s : σ → R} (X : CechDiagram P s) (d : P.Orientation)

/-- The integer grading with zero components in negative degrees. -/
@[expose] def grading : ℤ → Submodule (A ⧸ P.ideal) X.total :=
  Graded.extendByZero (_root_.DirectSum.summand (A ⧸ P.ideal) X.components)

instance : GradedAlgebra X.grading :=
  Graded.gradedAlgebraExtendByZero (_root_.DirectSum.summand (A ⧸ P.ideal) X.components)

theorem mem_grading_iff {i : ℕ} {x : X.total} :
    x ∈ X.grading i ↔ ∃ a : X.components i, X.incl i a = x := by
  rw [grading, Graded.extendByZero_natCast]
  exact _root_.DirectSum.mem_summand

theorem incl_mem_grading {i : ℕ} (a : X.components i) : X.incl i a ∈ X.grading i :=
  X.mem_grading_iff.mpr ⟨a, rfl⟩

theorem grading_of_neg {i : ℤ} (hi : i < 0) : X.grading i = ⊥ :=
  Graded.extendByZero_of_neg _ hi

/-- The Bockstein on the total cohomology ring. -/
@[expose] def totalBeta : X.total →ₗ[A ⧸ P.ideal] X.total :=
  _root_.DirectSum.toModule _ _ _ fun i ↦
    (_root_.DirectSum.lof (A ⧸ P.ideal) ℕ X.components (i + 1)).comp (X.beta d i).hom

theorem totalBeta_incl {i : ℕ} (a : X.components i) :
    X.totalBeta d (X.incl i a) = X.incl (i + 1) ((X.bockstein d i).hom a) :=
  _root_.DirectSum.toModule_lof (A ⧸ P.ideal) i a

theorem totalBeta_sq (x : X.total) : X.totalBeta d (X.totalBeta d x) = 0 := by
  induction x using _root_.DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | of i a =>
    have he : (X.bockstein d (i + 1)).hom ((X.bockstein d i).hom a) = 0 :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.bockstein_sq d i)) a
    exact (congrArg (X.totalBeta d) (X.totalBeta_incl d a)).trans
      ((X.totalBeta_incl d ((X.bockstein d i).hom a)).trans
        ((congrArg (X.incl (i + 1 + 1)) he).trans (map_zero _)))

theorem totalBeta_mul_incl {i j : ℕ} (a : X.components i) (b : X.components j) :
    X.totalBeta d (X.incl i a * X.incl j b) =
      X.totalBeta d (X.incl i a) * X.incl j b +
      (i : ℤ).negOnePow • (X.incl i a * X.totalBeta d (X.incl j b)) := by
  rw [Units.smul_def, Int.coe_negOnePow_natCast]
  erw [incl_mul (n := i + j) X rfl, totalBeta_incl, totalBeta_incl, totalBeta_incl,
    incl_mul X (show i + 1 + j = i + j + 1 by omega),
    incl_mul X (show i + (j + 1) = i + j + 1 by omega),
    bockstein_reducedCup, map_add, map_zsmul]

theorem totalBeta_mul {i : ℕ} (a : X.components i) (x : X.total) :
    X.totalBeta d (X.incl i a * x) =
      X.totalBeta d (X.incl i a) * x + (i : ℤ).negOnePow • (X.incl i a * X.totalBeta d x) := by
  induction x using _root_.DirectSum.induction_on with
  | zero => simp
  | of j b => exact X.totalBeta_mul_incl d a b
  | add x y hx hy =>
    rw [mul_add, map_add, hx, hy, mul_add, map_add, mul_add, smul_add, add_add_add_comm]

/-- The differential graded Hodge–Tate algebra in the chosen orientation. -/
theorem isDGAlgebra : TauCeti.IsDGAlgebra X.grading (X.totalBeta d) where
  map_mem {i x} hx := by
    by_cases hi : i < 0
    · rw [grading_of_neg X hi, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
    obtain ⟨a, rfl⟩ := X.mem_grading_iff.mp hx
    rw [totalBeta_incl]
    exact X.incl_mem_grading _
  sq_zero := X.totalBeta_sq d
  leibniz {i x} hx y := by
    by_cases hi : i < 0
    · rw [grading_of_neg X hi, Submodule.mem_bot] at hx
      simp [hx]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
    obtain ⟨a, rfl⟩ := X.mem_grading_iff.mp hx
    exact X.totalBeta_mul d a y

end TauCeti.Prism.Relative.CechDiagram
