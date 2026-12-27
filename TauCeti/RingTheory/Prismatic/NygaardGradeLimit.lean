/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardClosureGenerators
public import TauCeti.RingTheory.Prismatic.NygaardDerivedComplete
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BoundedTorsion
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop

/-!
# Recovering the Nygaard grade from the dense finite grades

The finite grades here are ordinary reductions of the graded modules.
Transversality gives parameter regularity on the actual grade, and
derived completeness then gives classical completeness. A compatible
family on the dense ideals determines a unique Nygaard class.
-/

public noncomputable section

open Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {D : Type*} [CommRing D] {θ : D →+* D} {r d : D}
  (hd : IsRegular d) (hr : θ r = r) (ht : ∀ x : D, d ∣ r * x → d ∣ x)
  (hD : IsDerivedComplete (span {r}) D)

local notation "N" => fil θ (span (singleton d))
local notation "G" => gr θ (span (singleton d))

include hd hr ht in
theorem grade_smul_eq_zero (i : ℕ) (x : G i) (hx : r • x = 0) : x = 0 := by
  apply grDividedFrobenius_injective θ hd
  have h := congrArg (grDividedFrobenius θ hd i) hx
  rw [map_smulₛₗ, hr, map_zero] at h
  rw [map_zero]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (grDividedFrobenius θ hd i x)
  rw [← hz] at h
  rw [← hz, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  apply ht
  rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  exact h

include hd hr ht hD in
theorem grade_adicComplete (i : ℕ) : IsAdicComplete (span {r}) (G i) := by
  have hc (n : ℕ) : IsDerivedComplete (span {r}) (N n) := by
    rw [fil_def]
    apply hD.comap_of_fg (Ideal.FG.pow (Submodule.fg_span_singleton _))
    rw [Ideal.map_span, Set.image_singleton, hr]
  have h := (hc (i + 1)).quotient_range (hc i)
    (Submodule.inclusion (fil_antitone (φ := θ) (J := span {d}) i.le_succ))
  rw [Submodule.range_inclusion] at h
  apply h.isAdicComplete_span_singleton_of_bounded_torsion (k := 0)
  intro x hx
  rw [pow_one] at hx
  rw [pow_zero, one_smul]
  exact grade_smul_eq_zero hd hr ht i x hx

/-- Ordinary reduction of the Nygaard grade. -/
@[expose] def gradeReduce (θ : D →+* D) (d r : D) (i n : ℕ) :
    gr θ (span {d}) i →ₗ[D] finiteGrade (fil θ (span {d})) r i n := by
  refine Submodule.mapQ _ _ LinearMap.id ?_
  intro x hx
  exact (mem_stepError_iff _ _).mpr ⟨x.val, hx, 0, Ideal.zero_mem _, by simp⟩

theorem gradeReduce_surjective (i n : ℕ) : Function.Surjective (gradeReduce θ d r i n) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem gradeReduce_compat (i : ℕ) {m n : ℕ} (h : m ≤ n) (x : G i) :
    finiteGradeReduce (N) r i h (gradeReduce θ d r i n x) = gradeReduce θ d r i m x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

theorem gradeReduce_eq_zero_iff (i n : ℕ) (x : G i) :
    gradeReduce θ d r i n x = 0 ↔ x ∈ span {r} ^ n • (⊤ : Submodule D (G i)) := by
  rw [span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_top_iff_exists]
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [gradeReduce, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    change x.val ∈ stepError (N) (r ^ n) i ↔ _
    constructor
    · intro hx
      obtain ⟨y, hy, z, hz, he⟩ := (mem_stepError_iff _ _).mp hx
      refine ⟨Submodule.Quotient.mk (⟨z, hz⟩ : N i), ?_⟩
      symm
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      change x.val - r ^ n * z ∈ N (i + 1)
      rwa [he, add_sub_cancel_right]
    · rintro ⟨z, hz⟩
      induction z using Submodule.Quotient.induction_on with
      | H z =>
        have h := hz.symm
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h
        exact (mem_stepError_iff _ _).mpr ⟨x.val - r ^ n * z.val, h, z.val, z.property,
          (sub_add_cancel _ _).symm⟩

include hd hr ht hD in
theorem gradeReduce_ext (i : ℕ) {x y : G i}
    (h : ∀ n, gradeReduce θ d r i n x = gradeReduce θ d r i n y) : x = y := by
  apply sub_eq_zero.mp
  apply (grade_adicComplete hd hr ht hD i).haus
  intro n
  rw [SModEq.zero, ← gradeReduce_eq_zero_iff, map_sub, h, sub_self]

include hd hr ht hD in
theorem gradeReduce_limit (i : ℕ) (x : ∀ n, finiteGrade (N) r i n)
    (hx : ∀ n, finiteGradeReduce (N) r i n.le_succ (x (n + 1)) = x n) :
    ∃! z : G i, ∀ n, gradeReduce θ d r i n z = x n := by
  have := grade_adicComplete hd hr ht hD i
  choose u hu using fun n ↦ gradeReduce_surjective i n (x n)
  have hc (n : ℕ) : u (n + 1) - u n ∈ span {r} ^ n • (⊤ : Submodule D (G i)) := by
    rw [← gradeReduce_eq_zero_iff, map_sub, hu, ← gradeReduce_compat i n.le_succ,
      hu, hx, sub_self]
  obtain ⟨z, hz⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem hc
  have he (n : ℕ) : gradeReduce θ d r i n z = x n := by
    have h := (gradeReduce_eq_zero_iff i n _).mpr (hz n)
    rw [map_sub, hu, sub_eq_zero] at h
    exact h.symm
  exact ⟨z, he, fun y hy ↦ gradeReduce_ext hd hr ht hD i (fun n ↦ (hy n).trans (he n).symm)⟩

include hd hr ht hD in
/-- Compatible classes in the dense finite grades lift to a unique
actual Nygaard class. -/
theorem grade_limit_of_dense (M : ℕ → Ideal D) (hM : ∀ i, M i ≤ N i)
    (i : ℕ) (x : ∀ n, finiteGrade M r i n)
    (hx : ∀ n, finiteGradeReduce M r i n.le_succ (x (n + 1)) = x n) :
    ∃! z : G i, ∀ n, gradeReduce θ d r i n z = finiteGradeMap M hM r i n (x n) := by
  refine gradeReduce_limit hd hr ht hD i (fun n ↦ finiteGradeMap M hM r i n (x n)) ?_
  intro n
  rw [finiteGradeMap_reduce, hx]

variable (M : ℕ → Ideal D)

/-- Compatible systems of dense finite classes. -/
def gradeTower (r : D) (i : ℕ) : Submodule D (∀ n, finiteGrade M r i n) where
  carrier := {x | ∀ n : ℕ, finiteGradeReduce M r i n.le_succ (x (n + 1)) = x n}
  zero_mem' := fun n ↦ map_zero _
  add_mem' := by
    intro x y hx hy n
    rw [Pi.add_apply, Pi.add_apply, map_add, hx n, hy n]
  smul_mem' := by
    intro c x hx n
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx n]

variable (hM : ∀ i, M i ≤ fil θ (span {d}) i)
  (hK : ModKernel θ r hd M hM) (ha : Antitone M)
  (hθ : span {r} ⊔ span {d} ≤ (span {r} ⊔ span {d}).comap θ) (hzero : M 0 = ⊤)

include hr ht hK ha hθ hD hzero in
theorem ModKernel.existsUnique_tower (i : ℕ) (z : G i) :
    ∃! x : gradeTower M r i, ∀ n, finiteGradeMap M hM r i n (x.val n) =
      gradeReduce θ d r i n z := by
  have hb := ModKernel.bijective_finiteGradeMap hd hr ht M hM hK ha hθ hD hzero i
  choose u hu using fun n ↦ (hb n).surjective (gradeReduce θ d r i n z)
  have hu' : u ∈ gradeTower M r i := by
    intro n
    apply (hb n).injective
    rw [← finiteGradeMap_reduce, hu, hu, gradeReduce_compat]
  refine ⟨⟨u, hu'⟩, hu, fun y hy ↦ Subtype.ext (funext fun n ↦ ?_)⟩
  exact (hb n).injective ((hy n).trans (hu n).symm)

/-- The actual grade is the inverse limit of the ordinary dense finite grades. -/
def ModKernel.gradeEquivTower (i : ℕ) :
    G i ≃ₗ[D] gradeTower M r i := by
  let H := ModKernel.existsUnique_tower hd hr ht hD M hM hK ha hθ hzero i
  let L (x : gradeTower M r i) := grade_limit_of_dense hd hr ht hD M hM i x.val x.property
  refine
    { toFun := fun z ↦ (H z).choose
      invFun := fun x ↦ (L x).choose
      left_inv := fun z ↦ ((L (H z).choose).choose_spec.2 z ?_).symm
      right_inv := fun x ↦ ((H (L x).choose).choose_spec.2 x ?_).symm
      map_add' := fun x y ↦ ((H (x + y)).choose_spec.2 _ ?_).symm
      map_smul' := fun c x ↦ ((H (c • x)).choose_spec.2 _ ?_).symm }
  · intro n
    change finiteGradeMap M hM r i n ((H x).choose.val n + (H y).choose.val n) = _
    rw [map_add, (H x).choose_spec.1, (H y).choose_spec.1, map_add]
  · intro n
    change finiteGradeMap M hM r i n (c • (H x).choose.val n) = gradeReduce θ d r i n (c • x)
    rw [map_smul, (H x).choose_spec.1, map_smul]
  · exact fun n ↦ (H z).choose_spec.1 n |>.symm
  · exact fun n ↦ (L x).choose_spec.1 n |>.symm

include hr ht hK ha hθ hD hzero in
theorem ModKernel.gradeEquivTower_apply (i n : ℕ) (z : G i) :
    finiteGradeMap M hM r i n
      ((ModKernel.gradeEquivTower hd hr ht hD M hM hK ha hθ hzero i z).val n) =
        gradeReduce θ d r i n z :=
  (ModKernel.existsUnique_tower hd hr ht hD M hM hK ha hθ hzero i z).choose_spec.1 n

end TauCeti.Prismatic.Nygaard
