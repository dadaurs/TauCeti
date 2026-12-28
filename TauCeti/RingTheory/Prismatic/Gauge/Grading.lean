/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Action
public import TauCeti.RingTheory.Prismatic.Gauge.RingGrading
public import TauCeti.Algebra.DirectSum.Internal

/-!
# The internal grading of a gauge module

The degree of the i-th summand is minus i. This realizes the grading as
a decomposition by W-submodules, compatible with the graded algebra action.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge.Diagram

variable {W : Type*} [CommRing W] {p : ℕ} (D : Diagram W p)

attribute [local instance] reesModule

/-- Internal homogeneous piece in degree j. -/
def grade (j : ℤ) : Submodule W D.Total := LinearMap.range (D.incl (-j))

/-- The grading reverses the filtration index. -/
def gradeEquiv (j : ℤ) : D.M (-j) ≃ₗ[W] D.grade j :=
  LinearEquiv.ofInjective (D.incl (-j)) (DirectSum.of_injective _)

theorem grade_neg (i : ℤ) : D.grade (-i) = LinearMap.range (D.incl i) := by rw [grade, neg_neg]

theorem isInternal_grade : DirectSum.IsInternal D.grade :=
  TauCeti.DirectSum.isInternal_of_lof D.gradeEquiv
    (DirectSum.lequivCongrLeft W (M := D.M) (Equiv.neg ℤ)).symm fun _ _ ↦
      DirectSum.lequivCongrLeft_symm_lof W (M := D.M) (h := Equiv.neg ℤ)

instance : DirectSum.Decomposition D.grade := D.isInternal_grade.chooseDecomposition

theorem t_smul_grade {j : ℤ} {x : D.Total} (hx : x ∈ D.grade j) :
    Gauge.t W p • x ∈ D.grade (1 + j) := by
  obtain ⟨i, hi⟩ : ∃ i : ℤ, -j = i + 1 := ⟨-j - 1, by omega⟩
  rw [grade, hi] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [t_smul_incl, grade, show -(1 + j) = i by omega]
  exact ⟨_, rfl⟩

theorem u_smul_grade {j : ℤ} {x : D.Total} (hx : x ∈ D.grade j) :
    Gauge.u W p • x ∈ D.grade (-1 + j) := by
  obtain ⟨y, rfl⟩ := hx
  rw [u_smul_incl, grade, show -(-1 + j) = -j + 1 by omega]
  exact ⟨_, rfl⟩

theorem monomial_smul_grade (i : ℤ) {j : ℤ} {x : D.Total} (hx : x ∈ D.grade j) :
    monomial W p i • x ∈ D.grade (i + j) := by
  induction i using Int.inductionOn' _ 0 with
  | zero => simpa using hx
  | succ i hi ih =>
    have he : monomial W p (i + 1) = Gauge.t W p * monomial W p i := by
      rw [← monomial_one, monomial_mul,
        show (1 : ℤ).toNat + i.toNat - (1 + i).toNat = 0 by omega,
        pow_zero, one_smul, add_comm i 1]
    rw [he, mul_smul, show i + 1 + j = 1 + (i + j) by omega]
    exact D.t_smul_grade ih
  | pred i hi ih =>
    have he : monomial W p (i - 1) = Gauge.u W p * monomial W p i := by
      rw [← monomial_neg_one, monomial_mul,
        show (-1 : ℤ).toNat + i.toNat - (-1 + i).toNat = 0 by omega,
        pow_zero, one_smul, show i - 1 = -1 + i by omega]
    rw [he, mul_smul, show i - 1 + j = -1 + (i + j) by omega]
    exact D.u_smul_grade ih

instance : SetLike.GradedSMul (piece W p) D.grade where
  smul_mem {i j} a x ha hx := by
    obtain ⟨b, rfl⟩ := (mem_piece_iff W p i a).mp ha
    rw [Algebra.smul_def b (monomial W p i), mul_smul, D.algebraMap_smul]
    exact (D.grade (i + j)).smul_mem b (D.monomial_smul_grade i hx)

end TauCeti.Prismatic.Gauge.Diagram
