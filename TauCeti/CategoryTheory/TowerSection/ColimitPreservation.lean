/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.LeftAdjointCocone

/-!
# Colimit preservation by the right adjoints of the stage functors

If evaluation preserves colimits of selected shapes, then a functor into the tower
preserves these colimits exactly when each component does. Consequently the colimit
comparison for left adjoints restricts to the full subcategories where the right
adjoints preserve the selected colimits.

This isolates the colimit preservation condition on the right adjoints in the tower
construction of Scholze, *Geometry and Higher Category Theory*, Definition 3.13.
-/

@[expose] public section

noncomputable section

universe v w u t v' u' s

namespace CategoryTheory.TowerSection

open Limits

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}

section Shape

variable {D : Type t} [Category.{w} D] (G : D ⥤ TowerSection R) {J : Type u'} [Category.{v'} J]

/-- Preservation of a colimit by a functor into the tower can be checked levelwise. -/
lemma preservesColimit_of_evaluation (K : J ⥤ D)
    (h : ∀ n, PreservesColimit K (G ⋙ evaluation R n)) : PreservesColimit K G where
  preserves {_} hc := ⟨isColimitOfEvaluation fun n ↦
    have := h n
    isColimitOfPreserves (G ⋙ evaluation R n) hc⟩

variable (J)

/-- Preservation of all colimits of one shape can likewise be checked levelwise. -/
lemma preservesColimitsOfShape_of_evaluation
    (h : ∀ n, PreservesColimitsOfShape J (G ⋙ evaluation R n)) :
    PreservesColimitsOfShape J G where
  preservesColimit {K} := preservesColimit_of_evaluation G K fun n ↦
    have := h n
    inferInstance

/-- For colimits computed levelwise, the componentwise criterion is also necessary. -/
lemma preservesColimitsOfShape_iff_evaluation [∀ n, PreservesColimitsOfShape J (evaluation R n)] :
    PreservesColimitsOfShape J G ↔ ∀ n, PreservesColimitsOfShape J (G ⋙ evaluation R n) :=
  ⟨fun _ _ ↦ inferInstance, preservesColimitsOfShape_of_evaluation G J⟩

end Shape

variable {ι : Type s} (J : ι → Type u') [∀ i, Category.{v'} (J i)]

/-- Left adjoints admitting a right adjoint that preserves colimits of the chosen shapes. -/
def hasRightAdjointPreserving (B : Type*) [Category* B] (D : Type t) [Category.{w} D] :
    ObjectProperty (B ⥤ D) :=
  fun F ↦ ∃ G : D ⥤ B, Nonempty (F ⊣ G) ∧ ∀ i, PreservesColimitsOfShape (J i) G

/-- Pseudococones with the corresponding condition on each individual leg. -/
def legsHaveRightAdjointsPreserving (L : ∀ n, C n ⥤ C (n + 1)) (D : Type t) [Category.{w} D] :
    ObjectProperty (Pseudococone L D) :=
  fun P ↦ ∀ n, hasRightAdjointPreserving J (C n) D (P.obj n)

variable (adj : ∀ n, L n ⊣ R n) [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  (D : Type t) [Category.{w} D]
  [∀ i n, PreservesColimitsOfShape (J i) (evaluation R n)]

/-- Restriction respects the preservation condition because the right adjoints to
the insertions are the evaluations. -/
def restrictionWithPreservation :
    (hasRightAdjointPreserving J (TowerSection R) D).FullSubcategory ⥤
      (legsHaveRightAdjointsPreserving J L D).FullSubcategory :=
  (legsHaveRightAdjointsPreserving J L D).lift
    ((hasRightAdjointPreserving J (TowerSection R) D).ι ⋙ toPseudococone adj D) (fun F n ↦ by
      obtain ⟨G, ⟨a⟩, h⟩ := F.property
      exact ⟨G ⋙ evaluation R n, ⟨(insertAtAdjunction adj n).comp a⟩,
        fun i ↦ (preservesColimitsOfShape_iff_evaluation G (J i)).mp (h i) n⟩)

/-- Fully faithful restriction on left adjoints with the specified preservation condition. -/
def fullyFaithfulRestrictionWithPreservation :
    (restrictionWithPreservation J adj D).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := (legsHaveRightAdjointsPreserving J L D).ι)
    (fullyFaithfulToPseudococone adj (hasRightAdjointPreserving J (TowerSection R) D)
      fun F hF _ ↦ by
        obtain ⟨_, ⟨a⟩, _⟩ := hF
        have := a.isLeftAdjoint
        infer_instance)

variable [HasColimitsOfShape ℕ D]

/-- If evaluations preserve colimits of the chosen shapes, the comparison equivalence
restricts to left adjoints whose right adjoints preserve colimits of those shapes. -/
instance : (restrictionWithPreservation J adj D).IsEquivalence where
  faithful := (fullyFaithfulRestrictionWithPreservation J adj D).faithful
  full := (fullyFaithfulRestrictionWithPreservation J adj D).full
  essSurj := by
    constructor
    intro P
    have hP : ∀ n, ∃ Q : D ⥤ C n, Nonempty (P.obj.obj n ⊣ Q) ∧
        ∀ i, PreservesColimitsOfShape (J i) Q := P.property
    choose Q hb hQ using hP
    let b (n : ℕ) := (hb n).some
    let G := Pseudococone.assembleRight adj P.obj b
    let a := adjunctionOfEvaluation (G := G) (F := P.obj.obj) b
    have hG (i : ι) : PreservesColimitsOfShape (J i) G :=
      preservesColimitsOfShape_of_evaluation G (J i) fun n ↦ hQ n i
    refine ⟨⟨_, G, ⟨a⟩, hG⟩, ⟨?_⟩⟩
    exact (legsHaveRightAdjointsPreserving J L D).isoMk
      (Pseudococone.restrictionIso adj P.obj b a)

end CategoryTheory.TowerSection
