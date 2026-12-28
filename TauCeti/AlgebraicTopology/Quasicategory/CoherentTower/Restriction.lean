/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Append
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.CategoricalFibration

/-!
# Categorical fibrations in the inverse system of finite coherent towers

The map forgetting just the last comparison is obtained by pulling back restriction
along the two endpoints of the walking isomorphism. The full restriction to the previous
segment is its composite with a product projection.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet.SectionDiagram

open coherentIso

variable (X : ℕ → SSet.{u}) (R : ∀ n, X (n + 1) ⟶ X n) (n : ℕ)

/-- Forget only the comparison at the highest level. -/
noncomputable def splitLast : (segment X R (n + 1)).sections ⟶
    (segment X R n).sections ⊗ X (n + 1) :=
  lift (restrict X R (Nat.le_succ n)) ((segment X R (n + 1)).ev (Fin.last (n + 1)))

@[reassoc (attr := simp)]
lemma splitLast_fst :
    splitLast X R n ≫ fst _ _ = restrict X R (Nat.le_succ n) :=
  lift_fst _ _

@[reassoc (attr := simp)]
lemma splitLast_snd :
    splitLast X R n ≫ snd _ _ = (segment X R (n + 1)).ev (Fin.last (n + 1)) :=
  lift_snd _ _

/-- Adjoining a level is base change of restriction to the ends of the walking
isomorphism. -/
theorem isPullback_splitLast :
    IsPullback (splitLast X R n) ((segment X R (n + 1)).step (Fin.last n))
      (boundaryPair (Y := X n) (fst _ _ ≫ (segment X R n).ev (Fin.last n)) (snd _ _ ≫ R n))
      ((pre ends).app (X n)) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply (comp_boundaryPair_eq_iff _ _ _ _).mpr
    constructor
    · refine (splitLast_fst_assoc X R n _).trans ?_
      exact (restrict_ev X R (Nat.le_succ n) (Fin.last n)).trans
        ((segment X R (n + 1)).step_source (Fin.last n)).symm
    · rw [splitLast_snd_assoc]
      exact ((segment X R (n + 1)).step_target (Fin.last n)).symm
  · intro K a b h e
    apply segment_succ_ext _ _ e
    · simpa only [Category.assoc, splitLast_fst] using congrArg (· ≫ fst _ _) h
    · have h' := congrArg (· ≫ snd _ _) h
      rw [Category.assoc, Category.assoc, splitLast_snd] at h'
      exact h'
  · intro K a p h
    obtain ⟨h₀, h₁⟩ := (comp_boundaryPair_eq_iff _ _ _ _).mp h
    let l := append (X := X) (R := R) (n := n) (a ≫ fst _ _) (a ≫ snd _ _) p
      (h₀.symm.trans (Category.assoc _ _ _).symm)
      (h₁.symm.trans (Category.assoc _ _ _).symm)
    refine ⟨l, ?_, append_step _ _ _ _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, splitLast_fst]
      exact append_restrict _ _ _ _ _
    · rw [Category.assoc, splitLast_snd]
      exact append_last _ _ _ _ _

variable [∀ i, Quasicategory (X i)]

instance categoricalFibration_splitLast : CategoricalFibration (splitLast X R n) := by
  have h := categoricalFibration_pre_app ends (X n)
  exact @CategoricalFibration.of_isPullback _ _ _ _ _ _ _ _ _ _
    (isPullback_splitLast X R n).flip h

/-- Restriction to the immediately preceding segment is a categorical fibration. -/
theorem categoricalFibration_restrict_succ :
    CategoricalFibration (restrict X R (Nat.le_succ n)) := by
  rw [← splitLast_fst]
  infer_instance

/-- Restriction to any initial segment is a categorical fibration. -/
instance categoricalFibration_restrict {m n : ℕ} (h : m ≤ n) :
    CategoricalFibration (restrict X R h) := by
  induction h with
  | refl =>
    rw [restrict_refl]
    infer_instance
  | @step n h ih =>
    rw [← restrict_comp X R (Nat.le_succ n) h]
    have := categoricalFibration_restrict_succ X R n
    exact CategoricalFibration.comp _ _

end SSet.SectionDiagram
