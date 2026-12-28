/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Last
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Limit

/-!
# Comparing the given inverse sequence with its coherent segments

Every level maps to its corresponding finite tower by applying the restriction maps and
using identity comparisons. These maps are strictly natural and are categorical equivalences
when the levels are quasicategories. Thus the original diagram admits a levelwise equivalent
diagram whose strict simplicial limit is the coherent tower.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalClosed Opposite Simplicial

namespace SSet.SectionDiagram

variable (X : ℕ → SSet.{u}) (R : ∀ n, X (n + 1) ⟶ X n)

/-- The composite restriction from level `n` to level `m`. -/
def transition {m n : ℕ} (h : m ≤ n) : X n ⟶ X m :=
  (CategoryTheory.Functor.ofOpSequence R).map (homOfLE h).op

@[simp]
lemma transition_refl (n : ℕ) : transition X R (le_refl n) = 𝟙 (X n) :=
  (CategoryTheory.Functor.ofOpSequence R).map_id (op n)

@[simp]
lemma transition_succ (n : ℕ) : transition X R (Nat.le_succ n) = R n :=
  CategoryTheory.Functor.ofOpSequence_map_homOfLE_succ R n

@[reassoc (attr := simp)]
lemma transition_comp {l m n : ℕ} (h : m ≤ n) (k : l ≤ m) :
    transition X R h ≫ transition X R k = transition X R (k.trans h) :=
  ((CategoryTheory.Functor.ofOpSequence R).map_comp (homOfLE h).op (homOfLE k).op).symm

/-- Extend an object downwards with identity comparisons. -/
noncomputable def descend (n : ℕ) : X n ⟶ (segment X R n).sections :=
  Family.lift
    { obj := fun i ↦ transition X R (Nat.le_of_lt_succ i.isLt)
      path := fun i ↦ transition X R (Nat.le_of_lt i.isLt) ≫ constMaps coherentIso (X i.val)
      source := fun i ↦ by
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (constMaps_evalAt coherentIso coherentIso.x₀ (X i.val))).trans
            (Category.comp_id _))
      target := fun i ↦ by
        have h : transition X R (show i.val + 1 ≤ n from i.isLt) ≫ R i.val =
            transition X R (Nat.le_of_lt i.isLt) := by
          rw [← transition_succ X R i.val, transition_comp]
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (constMaps_evalAt coherentIso coherentIso.x₁ (X i.val))).trans
            ((Category.comp_id _).trans h.symm)) }

@[reassoc (attr := simp)]
lemma descend_ev (n : ℕ) (i : Fin (n + 1)) :
    descend X R n ≫ (segment X R n).ev i = transition X R (Nat.le_of_lt_succ i.isLt) :=
  Family.lift_ev _ i

@[reassoc (attr := simp)]
lemma descend_step (n : ℕ) (i : Fin n) :
    descend X R n ≫ (segment X R n).step i =
      transition X R (Nat.le_of_lt i.isLt) ≫ constMaps coherentIso (X i.val) :=
  Family.lift_step _ i

@[reassoc (attr := simp)]
lemma descend_ev_last (n : ℕ) :
    descend X R n ≫ (segment X R n).ev (Fin.last n) = 𝟙 (X n) :=
  (descend_ev X R n _).trans (transition_refl X R n)

@[reassoc]
lemma descend_restrict {m n : ℕ} (h : m ≤ n) :
    descend X R n ≫ restrict X R h = transition X R h ≫ descend X R m := by
  apply hom_ext
  · intro i
    rw [Category.assoc, restrict_ev, Category.assoc, descend_ev]
    exact (descend_ev X R n (i.castLE (Nat.succ_le_succ h))).trans
      (transition_comp X R h (Nat.le_of_lt_succ i.isLt)).symm
  · intro i
    rw [Category.assoc, restrict_step, Category.assoc, descend_step]
    exact (descend_step X R n (i.castLE h)).trans
      (transition_comp_assoc X R h (Nat.le_of_lt i.isLt) _).symm

/-- A strict map of inverse systems from the given diagram to its finite segments. -/
noncomputable def replacement :
    CategoryTheory.Functor.ofOpSequence R ⟶ segments X R where
  app n := descend X R n.unop
  naturality _ _ f := (descend_restrict X R (leOfHom f.unop)).symm

/-- Each component of the replacement is a categorical equivalence. -/
theorem isCategoricalEquivalence_descend [∀ i, Quasicategory (X i)] (n : ℕ) :
    QCat.IsCategoricalEquivalence (ObjectProperty.homMk (descend X R n) :
      (⟨X n, inferInstance⟩ : QCat.{u}) ⟶ ⟨(segment X R n).sections, inferInstance⟩) := by
  refine (isCategoricalEquivalence_ev_last X R n).of_comp_right ?_
  apply QCat.IsCategoricalEquivalence.of_iso _ (QCat.IsCategoricalEquivalence.id _)
  exact eqToIso (ObjectProperty.hom_ext _ (descend_ev_last X R n).symm)

end SSet.SectionDiagram
