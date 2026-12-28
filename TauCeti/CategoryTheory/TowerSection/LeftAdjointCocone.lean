/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import TauCeti.CategoryTheory.TowerSection.Cones
public import TauCeti.CategoryTheory.TowerSection.Density
public import TauCeti.CategoryTheory.TowerSection.RightAdjoint

/-!
# The colimit property for left adjoints

For a sequence of fully faithful left adjoints with right adjoints `R n`, restricting
along the insertions identifies left adjoints out of `TowerSection R` with pseudococones
whose legs are left adjoints. The target category only needs sequential colimits.

This is an ordinary categorical counterpart to the colimit description of Stefanich
rings in Scholze, *Geometry and Higher Category Theory*, Definition 3.13. The assertion
here concerns left adjoints without a compactness condition.
-/

@[expose] public section

noncomputable section

universe v w u t

namespace CategoryTheory.TowerSection

open Limits CategoryTheory.Functor

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (adj : ∀ n, L n ⊣ R n) {D : Type t} [Category.{w} D]

namespace Pseudococone

variable (P : Pseudococone L D) {Q : ∀ n, D ⥤ C n} (b : ∀ n, P.obj n ⊣ Q n)

/-- The right adjoints of the legs, with the mates of the comparisons, form a pseudocone. -/
def rightCone : Pseudocone R D where
  obj := Q
  step n := (conjugateIsoEquiv ((adj n).comp (b (n + 1))) (b n) (P.step n)).symm

/-- The functor into the tower assembled from the right adjoints of the legs. -/
def assembleRight : D ⥤ TowerSection R :=
  (fromPseudocone R D).obj (rightCone adj P b)

variable [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  {F : TowerSection R ⥤ D} (a : F ⊣ assembleRight adj P b)

/-- Uniqueness of left adjoints identifies each restriction with the corresponding leg. -/
def legIso (n : ℕ) : insertAt adj n ⋙ F ≅ P.obj n :=
  (conjugateIsoEquiv (b n) ((insertAtAdjunction adj n).comp a)).symm (Iso.refl _)

lemma conjugate_legIso (n : ℕ) :
    conjugateEquiv (b n) ((insertAtAdjunction adj n).comp a) (legIso adj P b a n).hom =
      𝟙 (Q n) :=
  (conjugateEquiv (b n) ((insertAtAdjunction adj n).comp a)).apply_symm_apply _

/-- The leg isomorphisms respect the comparisons. Passing to mates turns this square
into the defining equation of the assembled pseudocone. -/
lemma legIso_comm (n : ℕ) :
    whiskerRight (insertAtSuccIso adj n).inv F ≫
        (Functor.associator _ _ _).hom ≫ whiskerLeft (L n) (legIso adj P b a (n + 1)).hom =
      (legIso adj P b a n).hom ≫ (P.step n).hom := by
  apply (conjugateEquiv ((adj n).comp (b (n + 1))) ((insertAtAdjunction adj n).comp a)).injective
  conv_rhs =>
    erw [← conjugateEquiv_comp _ (b n) _ (P.step n).hom (legIso adj P b a n).hom,
      conjugate_legIso]
  conv_lhs =>
    rw [← conjugateEquiv_comp _ (((adj n).comp (insertAtAdjunction adj (n + 1))).comp a),
      ← conjugateEquiv_comp _ ((adj n).comp ((insertAtAdjunction adj (n + 1)).comp a)),
      conjugateEquiv_whiskerLeft, conjugateEquiv_associator_hom, conjugateEquiv_whiskerRight,
      conjugate_legIso]
  have e : conjugateEquiv ((adj n).comp (insertAtAdjunction adj (n + 1)))
      (insertAtAdjunction adj n) (insertAtSuccIso adj n).inv = (comparison R n).inv :=
    (conjugateEquiv _ _).apply_symm_apply _
  erw [e, whiskerRight_id, Category.id_comp, Category.comp_id]
  apply NatTrans.ext
  funext Y
  exact Category.id_comp _

/-- The assembled left adjoint restricts to the original pseudococone. -/
def restrictionIso : (toPseudococone adj D).obj F ≅ P :=
  isoMk (legIso adj P b a) (fun n ↦ by
    apply NatTrans.ext
    funext A
    have h := NatTrans.congr_app (legIso_comm adj P b a n) A
    simp only [NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp] at h
    exact h)

end Pseudococone

variable [∀ n, (L n).Full] [∀ n, (L n).Faithful]

/-- The property of being a left adjoint out of the tower of sections. -/
def leftAdjoints (R : ∀ n, C (n + 1) ⥤ C n) (D : Type t) [Category.{w} D] :
    ObjectProperty (TowerSection R ⥤ D) := fun F ↦ F.IsLeftAdjoint

/-- Pseudococones all of whose legs are left adjoints. -/
def leftAdjointLegs (L : ∀ n, C n ⥤ C (n + 1)) (D : Type t) [Category.{w} D] :
    ObjectProperty (Pseudococone L D) := fun P ↦ ∀ n, (P.obj n).IsLeftAdjoint

variable (D)

/-- Restriction from left adjoints to pseudococones of left adjoints. -/
def leftAdjointRestriction :
    (leftAdjoints R D).FullSubcategory ⥤ (leftAdjointLegs L D).FullSubcategory :=
  (leftAdjointLegs L D).lift ((leftAdjoints R D).ι ⋙ toPseudococone adj D) (fun F n ↦ by
    have : F.obj.IsLeftAdjoint := F.property
    exact ((insertAtAdjunction adj n).comp (Adjunction.ofIsLeftAdjoint F.obj)).isLeftAdjoint)

/-- Restrictions of left adjoints form a fully faithful functor even without colimits in `D`. -/
def fullyFaithfulLeftAdjointRestriction : (leftAdjointRestriction adj D).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := (leftAdjointLegs L D).ι)
    (fullyFaithfulToPseudococone adj (leftAdjoints R D) fun F hF _ ↦ by
      have : F.IsLeftAdjoint := hF
      infer_instance)

variable [HasColimitsOfShape ℕ D]

/-- With sequential colimits in the target, every pseudococone of left adjoints
comes from a left adjoint on sections. -/
instance : (leftAdjointRestriction adj D).EssSurj where
  mem_essImage P := by
    have : ∀ n, (P.obj.obj n).IsLeftAdjoint := P.property
    let b (n : ℕ) := Adjunction.ofIsLeftAdjoint (P.obj.obj n)
    let G := Pseudococone.assembleRight adj P.obj b
    let a := adjunctionOfEvaluation (G := G) (F := P.obj.obj) b
    refine ⟨⟨_, a.isLeftAdjoint⟩, ⟨?_⟩⟩
    exact (leftAdjointLegs L D).isoMk (Pseudococone.restrictionIso adj P.obj b a)

/-- The category of sections has the colimit universal property for left adjoints
into a category admitting sequential colimits. -/
instance : (leftAdjointRestriction adj D).IsEquivalence where
  faithful := (fullyFaithfulLeftAdjointRestriction adj D).faithful
  full := (fullyFaithfulLeftAdjointRestriction adj D).full

end CategoryTheory.TowerSection
