/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import TauCeti.CategoryTheory.TowerSection.Colimits
public import TauCeti.CategoryTheory.TowerSection.EssentialImage

/-!
# Reconstruction from successive levels of a tower

The sections inserted from the individual levels of a section `X` form a sequence
whose colimit is `X`. The map from the approximation at level `n` is the counit of
the insertion adjunction, an isomorphism at each level up to `n`. Thus each level
of the diagram stabilizes, even without cocompleteness hypotheses.

This explains how an ordinary tower of the kind in Scholze, *Geometry and Higher
Category Theory*, Definition 3.13 can contain more objects than the union of the
images of its stages.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory.TowerSection

open Limits

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (adj : ∀ n, L n ⊣ R n) [∀ n, (L n).Full] [∀ n, (L n).Faithful]

/-- The map from the approximation at level `n` to the next approximation, induced by
the adjunct of the comparison. -/
def approximationMap (n : ℕ) :
    evaluation R n ⋙ insertAt adj n ⟶ evaluation R (n + 1) ⋙ insertAt adj (n + 1) :=
  Functor.whiskerLeft (evaluation R n) (insertAtSuccIso adj n).inv ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (stepAdjunct adj n) _

@[simp]
lemma approximationMap_app (n : ℕ) (X : TowerSection R) :
    (approximationMap adj n).app X =
      (insertAtSuccIso adj n).inv.app ((evaluation R n).obj X) ≫
      (insertAt adj (n + 1)).map ((stepAdjunct adj n).app X) := by
  simp [approximationMap]

@[reassoc (attr := simp)]
lemma approximationMap_counit (n : ℕ) :
    approximationMap adj n ≫ (insertAtAdjunction adj (n + 1)).counit =
      (insertAtAdjunction adj n).counit := by
  apply NatTrans.ext
  funext X
  rw [NatTrans.comp_app, approximationMap_app, Category.assoc]
  exact (congrArg ((insertAtSuccIso adj n).inv.app (X.obj n) ≫ ·)
    (insertAtSuccIso_hom_counit adj X n).symm).trans
      ((insertAtSuccIso adj n).inv_hom_id_app_assoc _ _)

/-- The diagram of successive approximations, natural in the section being approximated. -/
def approximation : ℕ ⥤ TowerSection R ⥤ TowerSection R :=
  Functor.ofSequence (X := fun n ↦ evaluation R n ⋙ insertAt adj n) (approximationMap adj)

@[simp]
lemma approximation_obj (n : ℕ) :
    (approximation adj).obj n = evaluation R n ⋙ insertAt adj n := rfl

@[simp]
lemma approximation_map_succ (n : ℕ) :
    (approximation adj).map (homOfLE (n.le_succ)) = approximationMap adj n :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- The counits give a cocone from the approximations to the identity functor. -/
def approximationCocone : Cocone (approximation adj) where
  pt := 𝟭 _
  ι := NatTrans.ofSequence (fun n ↦ (insertAtAdjunction adj n).counit) (fun n ↦ by
    rw [approximation_map_succ]
    exact (approximationMap_counit adj n).trans (Category.comp_id _).symm)

/-- The approximation at stage `k` has stabilized at each of the first `k + 1` levels. -/
lemma isIso_insertAt_counit_app (X : TowerSection R) {n k : ℕ} (h : n ≤ k) :
    IsIso (((insertAtAdjunction adj k).counit.app X).app n) := by
  have hk : IsIso (((insertAtAdjunction adj k).counit.app X).app k) := by
    change IsIso ((evaluation R k).map ((insertAtAdjunction adj k).counit.app X))
    infer_instance
  exact isIso_app_of_le _ h

/-- The counit cocone for an individual section. -/
def approximationCoconeAt (X : TowerSection R) : Cocone ((approximation adj).flip.obj X) :=
  ((CategoryTheory.evaluation _ _).obj X).mapCocone (approximationCocone adj)

@[simp]
lemma approximationCoconeAt_ι_app (X : TowerSection R) (k : ℕ) :
    (approximationCoconeAt adj X).ι.app k = (insertAtAdjunction adj k).counit.app X := rfl

/-- The approximation cocone is colimiting after evaluation at any fixed level. -/
def isColimitApproximationLevel (X : TowerSection R) (n : ℕ) :
    IsColimit ((evaluation R n).mapCocone (approximationCoconeAt adj X)) := by
  let c := (evaluation R n).mapCocone (approximationCoconeAt adj X)
  have h (k : ℕ) (hk : n ≤ k) : IsIso (c.ι.app k) := isIso_insertAt_counit_app adj X hk
  have hn := h n le_rfl
  have hs : ((approximation adj).flip.obj X ⋙ evaluation R n).IsEventuallyConstantFrom n := by
    intro k f
    have hk := h k (leOfHom f)
    exact IsIso.of_isIso_fac_right (c.w f)
  exact hs.isColimitOfIsIso c

/-- Any section is the sequential colimit of the insertions of its individual levels. -/
def isColimitApproximationAt (X : TowerSection R) :
    IsColimit (approximationCoconeAt adj X) :=
  isColimitOfEvaluation (isColimitApproximationLevel adj X)

/-- The level approximations have the identity as their colimit in the endofunctor category. -/
def isColimitApproximation : IsColimit (approximationCocone adj) :=
  evaluationJointlyReflectsColimits _ (isColimitApproximationAt adj)

/-- The approximation sequence stabilizes as a sequence of sections from stage `k`
exactly when the section already comes from that stage. -/
lemma approximation_isEventuallyConstantFrom_iff (X : TowerSection R) (k : ℕ) :
    ((approximation adj).flip.obj X).IsEventuallyConstantFrom k ↔
      (insertAt adj k).essImage X := by
  constructor
  · intro h
    exact (insertAtAdjunction adj k).isIso_counit_app_iff_mem_essImage.mp
      (h.isIso_ι_of_isColimit (isColimitApproximationAt adj X))
  · intro h j f
    have hi (i : ℕ) (hi : k ≤ i) : IsIso ((approximationCoconeAt adj X).ι.app i) :=
      (insertAtAdjunction adj i).isIso_counit_app_iff_mem_essImage.mpr
        (essImage_insertAt_mono adj hi X h)
    have h₁ := hi k le_rfl
    have h₂ := hi j (leOfHom f)
    exact IsIso.of_isIso_fac_right ((approximationCoconeAt adj X).w f)

end CategoryTheory.TowerSection
