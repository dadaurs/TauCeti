/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Colimits of sections of a tower

Evaluation at all levels jointly reflects colimits. If the restriction functors preserve the
relevant colimits, levelwise colimit cocones assemble into a colimit cocone of sections,
and evaluation preserves these colimits. Joint reflection also applies to the sequential
colimit of level approximations when the evaluations of its cocone are colimiting.
-/

@[expose] public section

noncomputable section

universe v w u t

namespace CategoryTheory.TowerSection

open Limits

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  {J : Type t} [Category.{w} J] {F : J ⥤ TowerSection R}

/-- Evaluations jointly reflect colimits. The colimiting cocone at level `n` is isomorphic
to the restriction of the one at level `n + 1`, so no preservation assumption is needed. -/
@[simps!]
def isColimitOfEvaluation {c : Cocone F} (hc : ∀ n, IsColimit ((evaluation R n).mapCocone c)) :
    IsColimit c where
  desc s :=
    let g (n : ℕ) : c.pt.obj n ⟶ s.pt.obj n := (hc n).desc ((evaluation R n).mapCocone s)
    { app := g
      comm n := by
        have h (k : ℕ) (j : J) : (c.ι.app j).app k ≫ g k = (s.ι.app j).app k :=
          (hc k).fac ((evaluation R k).mapCocone s) j
        apply (hc n).hom_ext
        intro j
        change (c.ι.app j).app n ≫ _ = (c.ι.app j).app n ≫ _
        rw [← Category.assoc, ← Hom.comm (Y := c.pt) (c.ι.app j) n, Category.assoc,
          ← Functor.map_comp, h, ← Category.assoc, h]
        exact (s.ι.app j).comm n }
  fac s j := hom_ext fun n ↦ (hc n).fac ((evaluation R n).mapCocone s) j
  uniq s m hm := hom_ext fun n ↦
    (hc n).uniq ((evaluation R n).mapCocone s) (m.app n) fun j ↦
      congrArg (fun f ↦ f.app n) (hm j)

section Diagram

variable [∀ n, PreservesColimit (F ⋙ evaluation R (n + 1)) (R n)]

/-- Assemble chosen colimit cocones at the individual levels. The comparison isomorphisms are
induced by the universal property of the restricted colimit cocones. -/
def colimitCoconeOfEvaluation (c : ∀ n, ColimitCocone (F ⋙ evaluation R n)) : ColimitCocone F where
  cocone :=
    { pt :=
        { obj n := (c n).cocone.pt
          step n := (c n).isColimit.coconePointsIsoOfNatIso
            (isColimitOfPreserves (R n) (c (n + 1)).isColimit)
            (F.isoWhiskerLeft (comparison R n)) }
      ι :=
        { app j :=
            { app n := (c n).cocone.ι.app j
              comm n := ((c n).isColimit.comp_coconePointsIsoOfNatIso_hom
                (isColimitOfPreserves (R n) (c (n + 1)).isColimit)
                (F.isoWhiskerLeft (comparison R n)) j).symm }
          naturality _ _ f := hom_ext fun n ↦ (c n).cocone.ι.naturality f } }
  isColimit := isColimitOfEvaluation fun n ↦ (c n).isColimit

@[simp]
lemma mapCocone_colimitCoconeOfEvaluation (c : ∀ n, ColimitCocone (F ⋙ evaluation R n)) (n : ℕ) :
    (evaluation R n).mapCocone (colimitCoconeOfEvaluation c).cocone = (c n).cocone := rfl

variable [∀ n, HasColimit (F ⋙ evaluation R n)]

lemma hasColimit_of_evaluation : HasColimit F :=
  HasColimit.mk (colimitCoconeOfEvaluation (F := F) fun n ↦ getColimitCocone (F ⋙ evaluation R n))

lemma preservesColimit_evaluation (n : ℕ) : PreservesColimit F (evaluation R n) :=
  preservesColimit_of_preserves_colimit_cocone
    (colimitCoconeOfEvaluation (F := F) fun k ↦ getColimitCocone (F ⋙ evaluation R k)).isColimit
    (colimit.isColimit (F ⋙ evaluation R n))

end Diagram

section Shape

variable [∀ n, HasColimitsOfShape J (C n)] [∀ n, PreservesColimitsOfShape J (R n)]

instance : HasColimitsOfShape J (TowerSection R) where
  has_colimit _ := hasColimit_of_evaluation

instance (n : ℕ) : PreservesColimitsOfShape J (evaluation R n) where
  preservesColimit := preservesColimit_evaluation n

end Shape

variable [∀ n, HasColimitsOfSize.{w, t} (C n)] [∀ n, PreservesColimitsOfSize.{w, t} (R n)]

instance : HasColimitsOfSize.{w, t} (TowerSection R) where

instance (n : ℕ) : PreservesColimitsOfSize.{w, t} (evaluation R n) where

end CategoryTheory.TowerSection
