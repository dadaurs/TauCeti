/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.CategoryTheory.TowerSection.InsertAt
public import TauCeti.CategoryTheory.TowerSection.Under

/-!
# Relative insertion into a tower

In the category under a section, one step of insertion is a pushout along the counit of
the corresponding adjunction. For a fully faithful left adjoint the unit of this new
adjunction is invertible at an object precisely when the right adjoint preserves that
pushout. Under this additional preservation hypothesis we construct fully faithful
insertions into the under category at every level.

This supplies an ordinary categorical criterion for the relative embeddings in Scholze,
*Geometry and Higher Category Theory*, Proposition 6.2.
-/

@[expose] public section

noncomputable section

universe v w u t

namespace CategoryTheory

open Limits

namespace Under

variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D] [HasPushouts D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.Full] [L.Faithful] {Y : D}

/-- For a fully faithful left adjoint the unit on the under category is invertible at
`X` exactly when the right adjoint preserves the pushout of `L.map X.hom` along the counit. -/
lemma isIso_postAdjunctionRight_unit_app_iff (X : Under (R.obj Y)) :
    IsIso ((postAdjunctionRight (Y := Y) adj).unit.app X) ↔
      PreservesColimit (span (L.map X.hom) (adj.counit.app Y)) R := by
  have p := IsPushout.of_hasPushout (L.map X.hom) (adj.counit.app Y)
  have h : Hom.right ((postAdjunctionRight (Y := Y) adj).unit.app X) =
      adj.unit.app X.right ≫ R.map (Limits.pushout.inl (L.map X.hom) (adj.counit.app Y)) :=
    postAdjunctionRight_unit_app_right adj X
  rw [← isIso_iff_of_reflects_iso _ (forget (R.obj Y)), forget_map, h,
    p.preservesColimit_span_iff]
  refine (isIso_comp_left_iff (adj.unit.app X.right) (R.map (Limits.pushout.inl _ _))).trans ?_
  exact ⟨fun _ ↦ IsPushout.of_vert_isIso (p.toCommSq.map R),
    fun h ↦ h.isIso_inl_of_isIso⟩

/-- Pushing the image of an arrow out along the counit is fully faithful when the right
adjoint preserves the resulting pushouts. -/
def fullyFaithfulPostPushout (Y : D)
    [∀ X : Under (R.obj Y), PreservesColimit (span (L.map X.hom) (adj.counit.app Y)) R] :
    (post L ⋙ pushout (adj.counit.app Y)).FullyFaithful := by
  have : IsIso (postAdjunctionRight (Y := Y) adj).unit :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦
      (isIso_postAdjunctionRight_unit_app_iff adj X).mpr inferInstance
  exact (postAdjunctionRight adj).fullyFaithfulLOfIsIsoUnit

end Under

namespace TowerSection

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (A : TowerSection R) (adj : ∀ n, L n ⊣ R n) [∀ n, HasPushouts (C (n + 1))]

/-- The forward relative transition changes base by the given comparison, applies the
left adjoint and pushes out along the counit. -/
def underExtension (n : ℕ) : Under (A.obj n) ⥤ Under (A.obj (n + 1)) :=
  Under.map (A.step n).inv ⋙ Under.post (L n) ⋙ Under.pushout ((adj n).counit.app (A.obj (n + 1)))

/-- The relative transition is right adjoint to extension. -/
def underAdjunction (n : ℕ) : A.underExtension adj n ⊣ A.underTransition n :=
  (Under.mapIso (A.step n)).toAdjunction.comp (Under.postAdjunctionRight (adj n))

variable [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  [∀ n (X : Under ((R n).obj (A.obj (n + 1)))),
    PreservesColimit (span ((L n).map X.hom) ((adj n).counit.app (A.obj (n + 1)))) (R n)]

/-- Full faithfulness of extension on the under categories. -/
def fullyFaithfulUnderExtension (n : ℕ) : (A.underExtension adj n).FullyFaithful :=
  (Under.mapIso (A.step n)).fullyFaithfulFunctor.comp
    (Under.fullyFaithfulPostPushout (adj n) (A.obj (n + 1)))

instance (n : ℕ) : (A.underExtension adj n).Full := (A.fullyFaithfulUnderExtension adj n).full

instance (n : ℕ) : (A.underExtension adj n).Faithful :=
  (A.fullyFaithfulUnderExtension adj n).faithful

/-- Insert an arrow under the object at level `k` into the category under `A`. -/
def relativeInsertAt (k : ℕ) : Under (A.obj k) ⥤ Under A :=
  insertAt (C := fun n ↦ Under (A.obj n)) (A.underAdjunction adj) k ⋙ A.sectionToUnder

/-- Relative insertion at level `k` is left adjoint to evaluating an arrow at level `k`. -/
def relativeInsertAtAdjunction (k : ℕ) : A.relativeInsertAt adj k ⊣ Under.post (evaluation R k) :=
  (insertAtAdjunction (C := fun n ↦ Under (A.obj n)) (A.underAdjunction adj) k).comp
    A.underEquivalence.symm.toAdjunction

/-- The relative insertion functor is fully faithful at every level. -/
def fullyFaithfulRelativeInsertAt (k : ℕ) : (A.relativeInsertAt adj k).FullyFaithful :=
  (fullyFaithfulInsertAt (C := fun n ↦ Under (A.obj n)) (A.underAdjunction adj) k).comp
    A.underEquivalence.symm.fullyFaithfulFunctor

instance (k : ℕ) : (A.relativeInsertAt adj k).Full :=
  (A.fullyFaithfulRelativeInsertAt adj k).full

instance (k : ℕ) : (A.relativeInsertAt adj k).Faithful :=
  (A.fullyFaithfulRelativeInsertAt adj k).faithful

/-- Evaluating a relatively inserted arrow recovers the original arrow. -/
def relativeInsertAtEvaluationIso (k : ℕ) :
    𝟭 (Under (A.obj k)) ≅ A.relativeInsertAt adj k ⋙ Under.post (evaluation R k) :=
  have : IsIso (A.relativeInsertAtAdjunction adj k).unit :=
    (A.relativeInsertAtAdjunction adj k).unit_isIso_of_L_fully_faithful
  asIso (A.relativeInsertAtAdjunction adj k).unit

/-- Extending an arrow once before inserting it gives the same relative section. -/
def relativeInsertAtSuccIso (k : ℕ) :
    A.underExtension adj k ⋙ A.relativeInsertAt adj (k + 1) ≅ A.relativeInsertAt adj k :=
  Functor.isoWhiskerRight
    (insertAtSuccIso (C := fun n ↦ Under (A.obj n)) (A.underAdjunction adj) k)
    A.sectionToUnder

/-- Relative essential images increase with the level of insertion. -/
lemma essImage_relativeInsertAt_mono :
    Monotone fun k ↦ (A.relativeInsertAt adj k).essImage := by
  apply monotone_nat_of_le_succ
  rintro k B ⟨X, ⟨e⟩⟩
  exact ⟨(A.underExtension adj k).obj X, ⟨(A.relativeInsertAtSuccIso adj k).app X ≪≫ e⟩⟩

end TowerSection

end CategoryTheory
