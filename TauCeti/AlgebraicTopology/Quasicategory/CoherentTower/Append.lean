/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Sequence

/-!
# Adjoining one level to a finite coherent tower

To extend a tower by a single level it suffices to supply a new object and a coherent
comparison from the former top level to its restriction.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet.SectionDiagram

open coherentIso

variable {X : ℕ → SSet.{u}} {R : ∀ n, X (n + 1) ⟶ X n} {n : ℕ} {K : SSet.{u}}

variable (a : K ⟶ (segment X R n).sections) (b : K ⟶ X (n + 1))
  (p : K ⟶ (ihom coherentIso).obj (X n))

/-- The extended family before applying representability. -/
noncomputable def appendFamily (h₀ : p ≫ evalAt x₀ _ = a ≫ (segment X R n).ev (Fin.last n))
    (h₁ : p ≫ evalAt x₁ _ = b ≫ R n) : (segment X R (n + 1)).Family K where
  obj := Fin.lastCases (motive := fun i ↦ K ⟶ X i.val) b (fun i ↦ a ≫ (segment X R n).ev i)
  path := Fin.lastCases (motive := fun i ↦ K ⟶ (ihom coherentIso).obj (X i.val)) p
    (fun i ↦ a ≫ (segment X R n).step i)
  source := by
    intro i
    dsimp only [segment]
    rw [Fin.lastCases_castSucc]
    cases i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact h₀
    | cast i =>
      rw [Fin.lastCases_castSucc]
      exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) ((segment X R n).step_source i))
  target := by
    intro i
    dsimp only [segment]
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      refine h₁.trans (congrArg (· ≫ R n) ?_)
      symm
      exact Fin.lastCases_last
    | cast i =>
      rw [Fin.lastCases_castSucc]
      refine Eq.trans ?_ (congrArg (· ≫ R i.val)
        (Fin.lastCases_castSucc (motive := fun j ↦ K ⟶ X j.val) (last := b)
          (cast := fun j ↦ a ≫ (segment X R n).ev j) i.succ).symm)
      exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
        ((segment X R n).step_target i)).trans (Category.assoc _ _ _).symm)

/-- Extend a tower by a last component and its comparison. -/
noncomputable def append (h₀ : p ≫ evalAt x₀ _ = a ≫ (segment X R n).ev (Fin.last n))
    (h₁ : p ≫ evalAt x₁ _ = b ≫ R n) : K ⟶ (segment X R (n + 1)).sections :=
  (appendFamily a b p h₀ h₁).lift

variable (h₀ : p ≫ evalAt x₀ _ = a ≫ (segment X R n).ev (Fin.last n))
  (h₁ : p ≫ evalAt x₁ _ = b ≫ R n)

@[reassoc (attr := simp)]
lemma append_last : append a b p h₀ h₁ ≫ (segment X R (n + 1)).ev (Fin.last (n + 1)) = b := by
  rw [append, Family.lift_ev]
  exact Fin.lastCases_last

@[reassoc (attr := simp)]
lemma append_step : append a b p h₀ h₁ ≫ (segment X R (n + 1)).step (Fin.last n) = p := by
  rw [append, Family.lift_step]
  exact Fin.lastCases_last

@[reassoc (attr := simp)]
lemma append_restrict : append a b p h₀ h₁ ≫ restrict X R (Nat.le_succ n) = a := by
  apply hom_ext
  · intro i
    rw [Category.assoc, restrict_ev]
    refine (Family.lift_ev _ i.castSucc).trans ?_
    exact Fin.lastCases_castSucc i
  · intro i
    rw [Category.assoc, restrict_step]
    refine (Family.lift_step _ i.castSucc).trans ?_
    exact Fin.lastCases_castSucc i

/-- Extensionality by the prefix, last vertex and last comparison. -/
lemma segment_succ_ext {f g : K ⟶ (segment X R (n + 1)).sections}
    (h : f ≫ restrict X R (Nat.le_succ n) = g ≫ restrict X R (Nat.le_succ n))
    (k : f ≫ (segment X R (n + 1)).ev (Fin.last (n + 1)) =
      g ≫ (segment X R (n + 1)).ev (Fin.last (n + 1)))
    (l : f ≫ (segment X R (n + 1)).step (Fin.last n) =
      g ≫ (segment X R (n + 1)).step (Fin.last n)) : f = g := by
  apply hom_ext
  · intro i
    cases i using Fin.lastCases with
    | last => exact k
    | cast i =>
      have e := congrArg (· ≫ (segment X R n).ev i) h
      rw [Category.assoc, Category.assoc, restrict_ev] at e
      exact e
  · intro i
    cases i using Fin.lastCases with
    | last => exact l
    | cast i =>
      have e := congrArg (· ≫ (segment X R n).step i) h
      rw [Category.assoc, Category.assoc, restrict_step] at e
      exact e

end SSet.SectionDiagram
