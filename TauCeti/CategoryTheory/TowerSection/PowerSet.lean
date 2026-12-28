/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.Data.Set.Lattice.Image
public import TauCeti.CategoryTheory.TowerSection.Approximation

/-!
# A section outside the union of the finite stages

In the constant tower of posets of subsets of `ℕ`, take restriction to be preimage
under successor. Its fully faithful left adjoint is direct image. The section with
value the whole set everywhere is a sequential colimit of strictly increasing stage
approximations, yet lies in none of the stage images.

This is an ordinary categorical example of the distinction between the tower and
the union of the stages in Scholze, *Geometry and Higher Category Theory*,
Definition 3.13. It does not involve higher presentable categories.
-/

@[expose] public section

namespace CategoryTheory.TowerSection

open Limits

section

universe v u

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (adj : ∀ n, L n ⊣ R n) [∀ n, (L n).Full] [∀ n, (L n).Faithful]

/-- Every section is a sequential colimit of objects from the union of the stage images. -/
lemma colimitsOfShape_iSup_essImage_insertAt :
    (⨆ k, (insertAt adj k).essImage).colimitsOfShape ℕ = ⊤ := by
  apply top_unique
  intro X _
  exact ⟨{
    diag := (approximation adj).flip.obj X
    ι := (approximationCoconeAt adj X).ι
    isColimit := isColimitApproximationAt adj X
    prop_diag_obj n := (ObjectProperty.prop_iSup_iff _ _).mpr
      ⟨n, (insertAt adj n).obj_mem_essImage (X.obj n)⟩ }⟩

end

namespace PowerSet

/-- The stages of the example, ordered by inclusion. -/
abbrev stage (_ : ℕ) := Set ℕ

/-- Restriction forgets membership of zero and shifts the remaining indices down. -/
def restriction (n : ℕ) : stage (n + 1) ⥤ stage n :=
  (Set.image_preimage (f := Nat.succ)).monotone_u.functor

/-- Direct image shifts the indices up and leaves zero out. -/
def shift (n : ℕ) : stage n ⥤ stage (n + 1) :=
  (Set.image_preimage (f := Nat.succ)).monotone_l.functor

/-- The image-preimage adjunction of the successor map. -/
def adjunction (n : ℕ) : shift n ⊣ restriction n :=
  (Set.image_preimage (f := Nat.succ)).adjunction

instance (n : ℕ) : (shift n).Full where
  map_surjective h := ⟨homOfLE ((Set.image_subset_image_iff Nat.succ_injective).mp h.le),
    Subsingleton.elim _ _⟩

/-- The whole set at every level, compatible with preimage under successor. -/
def univ : TowerSection restriction where
  obj _ := Set.univ
  step _ := Iso.refl _

/-- The whole set cannot be a direct image under successor because it contains zero. -/
lemma not_mem_essImage_shift (n : ℕ) : ¬ (shift n).essImage Set.univ := by
  rintro ⟨A, ⟨e⟩⟩
  have h : 0 ∈ Nat.succ '' A := e.inv.le (Set.mem_univ 0)
  obtain ⟨k, _, hk⟩ := h
  exact Nat.succ_ne_zero k hk

/-- The universal section lies outside every stage image. -/
lemma univ_not_mem_essImage_insertAt (n : ℕ) : ¬ (insertAt adjunction n).essImage univ := by
  intro h
  exact not_mem_essImage_shift n ((isIso_stepAdjunct_iff adjunction univ n).mp
    ((mem_essImage_insertAt_iff adjunction univ n).mp h n le_rfl))

/-- Even the union of all the stage images is a proper subcategory. -/
lemma iSup_essImage_insertAt_ne_top : (⨆ k, (insertAt adjunction k).essImage) ≠ ⊤ := by
  intro h
  have hu : (⨆ k, (insertAt adjunction k).essImage) univ := by rw [h]; trivial
  obtain ⟨n, hn⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hu
  exact univ_not_mem_essImage_insertAt n hn

/-- The union of the stage images fails to be closed under sequential colimits. -/
lemma not_isClosedUnderColimitsOfShape :
    ¬ (⨆ k, (insertAt adjunction k).essImage).IsClosedUnderColimitsOfShape ℕ := by
  intro h
  apply iSup_essImage_insertAt_ne_top
  apply top_unique
  rw [← colimitsOfShape_iSup_essImage_insertAt adjunction]
  exact ObjectProperty.colimitsOfShape_le _ _

/-- At level `n` the approximation from level `k` contains all indices `m` with
`n ≤ k + m`. In particular, as `k` grows, the omitted initial segment shrinks. -/
lemma mem_insertAt_univ_iff (k n m : ℕ) :
    m ∈ ((insertAt adjunction k).obj Set.univ).obj n ↔ n ≤ k + m := by
  let X := (insertAt adjunction k).obj Set.univ
  have h (j : ℕ) (hj : j ≤ k) : X.obj j = Set.univ := by
    have := isIso_insertAt_counit_app adjunction univ hj
    exact (asIso (((insertAtAdjunction adjunction k).counit.app univ).app j)).to_eq
  change m ∈ X.obj n ↔ _
  rcases le_total n k with hn | hn
  · rw [h n hn]
    exact iff_of_true (Set.mem_univ _) (hn.trans (Nat.le_add_right _ _))
  induction hn generalizing m with
  | refl =>
    rw [h k le_rfl]
    exact iff_of_true (Set.mem_univ _) (Nat.le_add_right _ _)
  | @step n hn ih =>
    have hX : (insertAt adjunction k).essImage X := (insertAt adjunction k).obj_mem_essImage _
    have := isIso_stepAdjunct_of_mem_essImage_insertAt adjunction hX hn
    have e : Nat.succ '' X.obj n = X.obj (n + 1) :=
      (asIso ((stepAdjunct adjunction n).app X)).to_eq
    rw [← e]
    cases m with
    | zero => simp [Set.mem_image, Nat.lt_succ_of_le hn]
    | succ m => simp [Set.mem_image, ih, ← Nat.add_assoc]

/-- Each successive approximation adds the index zero at a new level. -/
lemma not_isIso_approximationMap (n : ℕ) :
    ¬ IsIso ((approximationMap adjunction n).app univ) := by
  intro h
  have e : ((insertAt adjunction n).obj Set.univ).obj (n + 1) =
      ((insertAt adjunction (n + 1)).obj Set.univ).obj (n + 1) :=
    ((evaluation restriction (n + 1)).mapIso
      (asIso ((approximationMap adjunction n).app univ))).to_eq
  have h₀ := (mem_insertAt_univ_iff (n + 1) (n + 1) 0).mpr le_rfl
  rw [← e, mem_insertAt_univ_iff] at h₀
  exact Nat.not_succ_le_self n h₀

end PowerSet

end CategoryTheory.TowerSection
