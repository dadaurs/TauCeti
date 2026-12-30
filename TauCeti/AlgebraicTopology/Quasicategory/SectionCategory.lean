/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LiftBaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve
public import TauCeti.CategoryTheory.Comma.AgreeUpToTarget

/-!
# The homotopy category of sections of a diagram

Let `Y : I ⥤ SSet` be a diagram of quasicategories. The sections of its unstraightening
`∫ Y ⟶ N(I)` form a quasicategory, and we consider its homotopy category. Natural
transformations `Y ⟶ Y'` act on sections, and sections can be restricted along functors
`G : I' ⥤ I`. We record the compatibilities of these two operations, as equalities in the arrow
category.

## Main definitions

* `SSet.SectionCategory Y`
* `SSet.SectionCategory.map h`: the action of a natural transformation.
* `SSet.SectionCategory.restrict G Y`: the restriction along a functor.

## Main results

* `SSet.SectionCategory.arrow_restrict_map`: the operations commute.
* `SSet.SectionCategory.arrow_restrict_restrict`: restrictions compose.

## References

* J. Lurie, *Higher Topos Theory*, §3.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

open Functor.weightedNerve LiftCategory

variable {I I' I'' : Type u} [SmallCategory I] [SmallCategory I'] [SmallCategory I'']
  {Y Y' Y'' : I ⥤ SSet.{u}}

/-- The homotopy category of sections of the unstraightening of a diagram. -/
abbrev SectionCategory (Y : I ⥤ SSet.{u}) := LiftCategory (π Y) (𝟙 (nerve I))

namespace SectionCategory

/-- Natural transformations act on sections. -/
noncomputable abbrev map (h : Y ⟶ Y') : SectionCategory Y ⥤ SectionCategory Y' :=
  push (Functor.weightedNerve.map h) (map_π h) _

/-- Restriction of sections along a functor. -/
noncomputable abbrev restrict (G : I' ⥤ I) (Y : I ⥤ SSet.{u}) :
    SectionCategory Y ⥤ SectionCategory (G ⋙ Y) :=
  LiftCategory.baseChange (isPullback_baseChange Y G) (nerveMap G) (r := 𝟙 _) (r' := 𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])

variable [∀ i, Quasicategory (Y.obj i)]

/-- Actions of natural transformations compose. -/
lemma arrow_map_map (h : Y ⟶ Y') (h' : Y' ⟶ Y'') {a b : SectionCategory Y} (φ : a ⟶ b) :
    Arrow.mk ((map h').map ((map h).map φ)) = Arrow.mk ((map (h ≫ h')).map φ) := by
  rw [push_map_push_map]
  have key {F F' : Y.weightedNerve ⟶ Y''.weightedNerve} (e : F = F') (hF : F ≫ π Y'' = π Y)
      (hF' : F' ≫ π Y'' = π Y) : Arrow.mk ((push F hF (𝟙 (nerve I))).map φ) =
        Arrow.mk ((push F' hF' (𝟙 (nerve I))).map φ) := by
    subst e
    rfl
  exact key (map_comp h h').symm _ _

/-- Restriction commutes with the action of natural transformations. -/
lemma arrow_restrict_map (G : I' ⥤ I) (h : Y ⟶ Y') {a b : SectionCategory Y} (φ : a ⟶ b) :
    Arrow.mk ((restrict G Y').map ((map h).map φ)) =
      Arrow.mk ((map (G.whiskerLeft h)).map ((restrict G Y).map φ)) :=
  arrow_push_baseChange _ _ _ _ _ _ _ _ (map_whiskerLeft_baseChange G h) φ

/-- Restrictions compose. -/
lemma arrow_restrict_restrict (G : I' ⥤ I) (G' : I'' ⥤ I') {a b : SectionCategory Y} (φ : a ⟶ b) :
    Arrow.mk ((restrict G' (G ⋙ Y)).map ((restrict G Y).map φ)) =
      Arrow.mk ((restrict (G' ⋙ G) Y).map φ) := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  have w (V : SSet.{u}) (f : V ⟶ (G' ⋙ G ⋙ Y).weightedNerve) (g : V ⟶ (G ⋙ Y).weightedNerve)
      (h : f ≫ baseChange Y (G' ⋙ G) = g ≫ baseChange Y G)
      (h' : f ≫ π (G' ⋙ G ⋙ Y) ≫ nerveMap G' = g ≫ π (G ⋙ Y)) :
      f ≫ baseChange (G ⋙ Y) G' = g :=
    (isPullback_baseChange Y G).hom_ext h (by rw [Category.assoc, baseChange_π]; exact h')
  rw [baseChange_map_homClass (isPullback_baseChange Y G),
    baseChange_map_homClass (isPullback_baseChange Y (G' ⋙ G))]
  have ho (a : SectionCategory Y) : ((restrict (G' ⋙ G) Y).obj a).val ≫ baseChange (G ⋙ Y) G' =
      nerveMap G' ≫ ((restrict G Y).obj a).val := by
    refine w _ _ _ ?_ ?_
    · rw [Category.assoc, baseChange_obj_val_comp, baseChange_obj_val_comp]
      rfl
    · rw [Category.assoc, ((restrict G Y).obj a).property]
      exact (congrArg (· ≫ nerveMap G') ((restrict (G' ⋙ G) Y).obj a).property).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine arrow_baseChange_map_homClass_eq _ _ _ (a := (restrict G Y).obj a)
    (c := (restrict G Y).obj b) _ _ (a' := (restrict (G' ⋙ G) Y).obj a)
      (c' := (restrict (G' ⋙ G) Y).obj b) _ _ (ho a) (ho b) (w _ _ _ ?_ ?_)
  · rw [Category.assoc, baseChangeHomotopy_h_comp, baseChangeHomotopy_h_comp,
      ← comp_whiskerRight_assoc]
    rfl
  · rw [Category.assoc, baseChangeHomotopy_h_snd, whiskerRight_fst_assoc]
    exact (congrArg (· ≫ nerveMap G') (baseChangeHomotopy_h_snd (isPullback_baseChange Y (G' ⋙ G))
      (nerveMap (G' ⋙ G)) _ H hH)).trans (by
        rw [Category.assoc, Category.id_comp, Category.comp_id])

/-- Restriction along the identity. -/
lemma arrow_restrict_id {a b : SectionCategory Y} (φ : a ⟶ b) :
    Arrow.mk ((restrict (𝟭 I) Y).map φ) = Arrow.mk φ := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  exact arrow_baseChange_map_homClass_eq _ _ _ H hH (a' := a) (c' := b) H hH rfl rfl rfl

end SectionCategory

end SSet

end
