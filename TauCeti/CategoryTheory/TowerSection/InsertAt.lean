/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.TowerSection.Insertion
public import TauCeti.CategoryTheory.TowerSection.Tail

/-!
# Insertion into an arbitrary level of a tower

An object of level `k` extends to the tail by iterating the fully faithful left
adjoints. Recovering the earlier levels by restriction gives a fully faithful left
adjoint to evaluation at `k`. This is the ordinary categorical part of the tower of
embeddings in Scholze, *Geometry and Higher Category Theory*, Proposition 6.2.
-/

@[expose] public section

universe v u

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (adj : ∀ n, L n ⊣ R n) [∀ n, (L n).Full] [∀ n, (L n).Faithful]

/-- Insert at level `k` by extending upwards and then reconstructing the omitted levels. -/
noncomputable def insertAt (k : ℕ) : C k ⥤ TowerSection R :=
  insertion (C := fun n ↦ C (k + n)) (fun n ↦ adj (k + n)) ⋙ (dropEquivalence R k).inverse

/-- Insertion at level `k` is left adjoint to evaluation at that level. -/
noncomputable def insertAtAdjunction (k : ℕ) : insertAt adj k ⊣ evaluation R k :=
  (insertionAdjunction (C := fun n ↦ C (k + n)) (fun n ↦ adj (k + n))).comp
    (dropEquivalence R k).symm.toAdjunction

/-- Insertion at each level embeds that category fully faithfully into the tower. -/
noncomputable def fullyFaithfulInsertAt (k : ℕ) : (insertAt adj k).FullyFaithful :=
  (fullyFaithfulInsertion (C := fun n ↦ C (k + n)) (fun n ↦ adj (k + n))).comp
    (dropEquivalence R k).symm.fullyFaithfulFunctor

instance (k : ℕ) : (insertAt adj k).Full := (fullyFaithfulInsertAt adj k).full

instance (k : ℕ) : (insertAt adj k).Faithful := (fullyFaithfulInsertAt adj k).faithful

/-- Evaluating the inserted section at the original level recovers the object naturally. -/
noncomputable def insertAtEvaluationIso (k : ℕ) :
    𝟭 (C k) ≅ insertAt adj k ⋙ evaluation R k :=
  asIso (insertAtAdjunction adj k).unit

/-- Inserting at zero recovers the direct iterative construction. -/
noncomputable def insertAtZeroIso : insertAt adj 0 ≅ insertion adj :=
  (conjugateIsoEquiv (insertionAdjunction adj) (insertAtAdjunction adj 0)).symm (Iso.refl _)

/-- Inserting after one application of the left adjoint is naturally isomorphic to
inserting at the preceding stage. This is the mate of the tower comparison. -/
noncomputable def insertAtSuccIso (k : ℕ) : L k ⋙ insertAt adj (k + 1) ≅ insertAt adj k :=
  (conjugateIsoEquiv (insertAtAdjunction adj k)
    ((adj k).comp (insertAtAdjunction adj (k + 1)))).symm (comparison R k)

/-- The essential images of the stage embeddings form an increasing sequence. -/
lemma essImage_insertAt_mono : Monotone fun k ↦ (insertAt adj k).essImage := by
  apply monotone_nat_of_le_succ
  rintro k X ⟨A, ⟨e⟩⟩
  exact ⟨(L k).obj A, ⟨(insertAtSuccIso adj k).app A ≪≫ e⟩⟩

end CategoryTheory.TowerSection
