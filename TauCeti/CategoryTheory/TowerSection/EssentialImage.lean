/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.InsertAt

/-!
# Essential images of the level embeddings

The comparison of a section is invertible by definition, while its adjunct need
not be invertible. An object comes from level `k` exactly when every such adjunct
at levels `n ≥ k` is invertible. The requirement on the whole tail is important for
the notion of affineness in Scholze, *Geometry and Higher Category Theory*,
Definition 6.5 and Warning 6.7.
-/

@[expose] public section

universe v u

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (adj : ∀ n, L n ⊣ R n)

/-- The adjunct of the comparison of a tower section. -/
def stepAdjunct (n : ℕ) : evaluation R n ⋙ L n ⟶ evaluation R (n + 1) where
  app X := ((adj n).homEquiv _ _).symm (X.step n).hom
  naturality X Y f :=
    (adj n).homEquiv_naturality_right_square (f.app n) (Y.step n).hom (X.step n).hom
      (f.app (n + 1)) (f.comm n).symm

variable {X Y : TowerSection R} {k n : ℕ}

/-- An isomorphism at one level remains an isomorphism at all lower levels. -/
lemma isIso_app_of_le (f : X ⟶ Y) (h : n ≤ k) [IsIso (f.app k)] : IsIso (f.app n) := by
  induction h using Nat.decreasingInduction with
  | self => infer_instance
  | of_succ i _ ih =>
    rw [app_eq f i]
    infer_instance

/-- Between sections with invertible adjuncts from level `k` on, evaluation at `k`
detects isomorphisms. -/
lemma isIso_iff_isIso_app (f : X ⟶ Y)
    (hX : ∀ n ≥ k, IsIso ((stepAdjunct adj n).app X))
    (hY : ∀ n ≥ k, IsIso ((stepAdjunct adj n).app Y)) :
    IsIso f ↔ IsIso (f.app k) := by
  refine ⟨fun hf ↦ (isIso_iff f).mp hf k, fun hf ↦ (isIso_iff f).mpr fun n ↦ ?_⟩
  rcases le_total n k with h | h
  · exact isIso_app_of_le f h
  induction h with
  | refl => exact hf
  | @step n hn ih =>
    have h₁ := hX n hn
    have h₂ := hY n hn
    have h₃ : IsIso ((evaluation R n ⋙ L n).map f) := (L n).map_isIso (f.app n)
    change IsIso ((evaluation R (n + 1)).map f)
    exact IsIso.of_isIso_fac_left ((stepAdjunct adj n).naturality f).symm

variable [∀ n, (L n).Full] [∀ n, (L n).Faithful]

/-- The adjunct is invertible precisely when the next object comes from the current level. -/
lemma isIso_stepAdjunct_iff (X : TowerSection R) (n : ℕ) :
    IsIso ((stepAdjunct adj n).app X) ↔ (L n).essImage (X.obj (n + 1)) := by
  change IsIso ((L n).map (X.step n).hom ≫ (adj n).counit.app (X.obj (n + 1))) ↔ _
  rw [isIso_comp_left_iff, (adj n).isIso_counit_app_iff_mem_essImage]

/-- Sections from level `k` have invertible comparison adjuncts at all higher levels. -/
lemma isIso_stepAdjunct_of_mem_essImage_insertAt
    (hX : (insertAt adj k).essImage X) (h : k ≤ n) :
    IsIso ((stepAdjunct adj n).app X) := by
  obtain ⟨A, ⟨e⟩⟩ := essImage_insertAt_mono adj h X hX
  rw [isIso_stepAdjunct_iff]
  refine ⟨A, ⟨?_⟩⟩
  exact (insertAtEvaluationIso adj (n + 1)).app ((L n).obj A) ≪≫
    (evaluation R (n + 1)).mapIso ((insertAtSuccIso adj n).app A ≪≫ e)

/-- A section is in the essential image of level `k` exactly when all comparison
adjuncts from that level on are invertible. -/
lemma mem_essImage_insertAt_iff (X : TowerSection R) (k : ℕ) :
    (insertAt adj k).essImage X ↔ ∀ n ≥ k, IsIso ((stepAdjunct adj n).app X) := by
  refine ⟨fun hX _ hn ↦ isIso_stepAdjunct_of_mem_essImage_insertAt adj hX hn, fun hX ↦ ?_⟩
  rw [← (insertAtAdjunction adj k).isIso_counit_app_iff_mem_essImage]
  apply (isIso_iff_isIso_app adj _ (fun _ hn ↦
    isIso_stepAdjunct_of_mem_essImage_insertAt adj ((insertAt adj k).obj_mem_essImage _) hn) hX).mpr
  change IsIso ((evaluation R k).map ((insertAtAdjunction adj k).counit.app X))
  infer_instance

/-- Factoring the counit through the next stage uses precisely the comparison adjunct. -/
@[reassoc]
lemma insertAtSuccIso_hom_counit (X : TowerSection R) (n : ℕ) :
    (insertAtSuccIso adj n).hom.app (X.obj n) ≫ (insertAtAdjunction adj n).counit.app X =
      (insertAt adj (n + 1)).map ((stepAdjunct adj n).app X) ≫
        (insertAtAdjunction adj (n + 1)).counit.app X := by
  have e := conjugateEquiv_counit_symm (insertAtAdjunction adj n)
    ((adj n).comp (insertAtAdjunction adj (n + 1))) (comparison R n).hom X
  rw [Adjunction.comp_counit_app, Functor.comp_map, ← Category.assoc,
    ← Functor.map_comp] at e
  exact e.symm

end CategoryTheory.TowerSection
