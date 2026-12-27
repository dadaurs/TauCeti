/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Coordinates on the adic completion of a direct sum

For a family of complete modules, the completion of their direct sum consists of
the families tending to zero adically. Reduction to any fixed precision is detected
by simultaneous reduction in all coordinates.
-/

public section

open AdicCompletion Filter

namespace DirectSum

variable {J : Type*} {R : Type*} [CommRing R] (I : Ideal R)
    (M : J → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]

/-- Membership in the ideal multiple of a direct sum is tested coordinatewise. -/
theorem mem_smul_top_iff (m : ⨁ j, M j) :
    m ∈ I • (⊤ : Submodule R (⨁ j, M j)) ↔
      ∀ j, m j ∈ I • (⊤ : Submodule R (M j)) := by
  classical
  refine ⟨fun h j ↦ Submodule.smul_top_le_comap_smul_top I (component R J M j) h, fun h ↦ ?_⟩
  rw [← DFinsupp.sum_single (f := m)]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_top_le_comap_smul_top I (lof R J M j) (h j)

variable [∀ j, IsAdicComplete I (M j)]

/-- The projection from a completed direct sum onto a complete summand. -/
noncomputable def adicCoord (j : J) : AdicCompletion I (⨁ j, M j) →ₗ[R] M j :=
  (AdicCompletion.ofLinearEquiv I (M j)).symm.toLinearMap ∘ₗ
    (AdicCompletion.map I (component R J M j)).restrictScalars R

/-- Completing the projection agrees with projecting and then completing. -/
theorem of_adicCoord (j : J) (x : AdicCompletion I (⨁ j, M j)) :
    AdicCompletion.of I (M j) (adicCoord I M j x) =
      AdicCompletion.map I (component R J M j) x :=
  AdicCompletion.of_ofLinearEquiv_symm I _

/-- On the ordinary direct sum one recovers the original coordinates. -/
@[simp]
theorem adicCoord_of (j : J) (m : ⨁ j, M j) :
    adicCoord I M j (AdicCompletion.of I _ m) = m j := by
  simp [adicCoord, AdicCompletion.map_of]
  rfl

/-- A representative of the reduction approximates every coordinate to that precision. -/
theorem adicCoord_sub_repr_mem {n : ℕ} {x : AdicCompletion I (⨁ j, M j)} {m : ⨁ j, M j}
    (hm : AdicCompletion.eval I _ n x = Submodule.Quotient.mk m) (j : J) :
    adicCoord I M j x - m j ∈ I ^ n • (⊤ : Submodule R (M j)) := by
  have h := congrArg (fun y ↦ y.val n) (of_adicCoord I M j x)
  simp only [AdicCompletion.of_apply, AdicCompletion.map_val_apply] at h
  rw [← AdicCompletion.eval_apply, hm, LinearMap.reduceModIdeal_apply] at h
  rw [← Submodule.Quotient.eq]
  exact h

/-- A completed sum vanishes to order `n` exactly when all its coordinates do. -/
theorem eval_eq_zero_iff_adicCoord_mem {n : ℕ} {x : AdicCompletion I (⨁ j, M j)} :
    AdicCompletion.eval I _ n x = 0 ↔
      ∀ j, adicCoord I M j x ∈ I ^ n • (⊤ : Submodule R (M j)) := by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I _ n x)
  have hsub := adicCoord_sub_repr_mem I M hm.symm
  rw [← hm, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using add_mem (hsub i) h
  · simpa using sub_mem h (hsub i)

/-- The completed projections jointly distinguish elements. -/
theorem adicCoord_ext {x y : AdicCompletion I (⨁ j, M j)}
    (h : ∀ j, adicCoord I M j x = adicCoord I M j y) : x = y := by
  rw [← sub_eq_zero]
  refine AdicCompletion.ext fun n ↦ ?_
  rw [← AdicCompletion.eval_apply, AdicCompletion.val_zero_apply, eval_eq_zero_iff_adicCoord_mem]
  simp [h]

/-- Coordinates tend to zero along the cofinite filter. -/
theorem adicCoord_decay (x : AdicCompletion I (⨁ j, M j)) (n : ℕ) :
    ∀ᶠ j in cofinite, adicCoord I M j x ∈ I ^ n • (⊤ : Submodule R (M j)) := by
  classical
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I _ n x)
  refine eventually_cofinite.mpr (m.support.finite_toSet.subset fun j hj ↦ ?_)
  rw [Finset.mem_coe, DFinsupp.mem_support_iff]
  intro h
  exact hj (by simpa [h] using adicCoord_sub_repr_mem I M hm.symm j)

/-- A decaying family is the family of coordinates of an element of the completed sum. -/
theorem exists_adicCoord_eq (b : ∀ j, M j)
    (hb : ∀ n : ℕ, ∀ᶠ j in cofinite, b j ∈ I ^ n • (⊤ : Submodule R (M j))) :
    ∃ x : AdicCompletion I (⨁ j, M j), ∀ j, adicCoord I M j x = b j := by
  classical
  let t := fun n ↦ (eventually_cofinite.mp (hb n)).toFinset
  let s : ℕ → ⨁ j, M j := fun n ↦ DFinsupp.mk (t n) fun j ↦ b j
  have hs (n : ℕ) (j : J) : s n j - b j ∈ I ^ n • (⊤ : Submodule R (M j)) := by
    by_cases hj : j ∈ t n
    · simp [s, DFinsupp.mk_of_mem hj]
    · have h : b j ∈ I ^ n • (⊤ : Submodule R (M j)) := by simpa [t] using hj
      simpa [s, DFinsupp.mk_of_notMem hj] using neg_mem h
  let f := AdicCauchySequence.mk I (⨁ j, M j) s fun n ↦ by
    rw [SModEq.sub_mem, mem_smul_top_iff]
    intro j
    simpa using sub_mem (hs n j)
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ) (hs (n + 1) j))
  refine ⟨AdicCompletion.mk I _ f, fun j ↦ ?_⟩
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
  rw [SModEq.sub_mem]
  have h := adicCoord_sub_repr_mem I M (n := n) (x := AdicCompletion.mk I _ f) (m := s n)
    (by simp only [f, AdicCompletion.eval_apply, AdicCompletion.mk_apply_coe, Submodule.mkQ_apply,
      AdicCauchySequence.mk_coe]) j
  simpa using add_mem h (hs n j)

end DirectSum
