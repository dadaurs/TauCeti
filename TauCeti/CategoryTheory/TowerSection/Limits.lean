/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Limits of sections of a tower

Evaluation at all levels jointly reflects limits. If the restriction functors preserve the
relevant limits, levelwise limit cones assemble into a limit cone of sections, and evaluation
preserves these limits. This proves the ordinary categorical form of the levelwise limit
law in RationalAnalyticPrismatization §0.1.
-/

@[expose] public section

noncomputable section

universe v w u t

namespace CategoryTheory.TowerSection

open Limits

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  {J : Type t} [Category.{w} J] {F : J ⥤ TowerSection R}

/-- Evaluations jointly reflect limits. The limiting cone at level `n` is isomorphic
to the restriction of the one at level `n + 1`, so no preservation assumption is needed. -/
@[simps!]
def isLimitOfEvaluation {c : Cone F} (hc : ∀ n, IsLimit ((evaluation R n).mapCone c)) :
    IsLimit c where
  lift s :=
    let g (n : ℕ) : s.pt.obj n ⟶ c.pt.obj n := (hc n).lift ((evaluation R n).mapCone s)
    { app := g
      comm n := by
        have h (k : ℕ) (j : J) : g k ≫ (c.π.app j).app k = (s.π.app j).app k :=
          (hc k).fac ((evaluation R k).mapCone s) j
        apply (IsLimit.mapConeEquiv (comparison R n) (hc n)).hom_ext
        intro j
        change _ ≫ (R n).map ((c.π.app j).app (n + 1)) =
          _ ≫ (R n).map ((c.π.app j).app (n + 1))
        rw [Category.assoc, ← Functor.map_comp, h, Category.assoc,
          Hom.comm (X := c.pt) (c.π.app j) n, ← Category.assoc, h]
        exact (s.π.app j).comm n }
  fac s j := hom_ext fun n ↦ (hc n).fac ((evaluation R n).mapCone s) j
  uniq s m hm := hom_ext fun n ↦
    (hc n).uniq ((evaluation R n).mapCone s) (m.app n) fun j ↦
      congrArg (fun f ↦ f.app n) (hm j)

section Diagram

variable [∀ n, PreservesLimit (F ⋙ evaluation R (n + 1)) (R n)]

/-- Assemble chosen limit cones at the individual levels. The comparison isomorphisms are
induced by the universal property of the restricted limit cones. -/
def limitConeOfEvaluation (c : ∀ n, LimitCone (F ⋙ evaluation R n)) : LimitCone F where
  cone :=
    { pt :=
        { obj n := (c n).cone.pt
          step n := (c n).isLimit.conePointsIsoOfNatIso
            (isLimitOfPreserves (R n) (c (n + 1)).isLimit)
            (F.isoWhiskerLeft (comparison R n)) }
      π :=
        { app j :=
            { app n := (c n).cone.π.app j
              comm n := (c n).isLimit.conePointsIsoOfNatIso_hom_comp
                (isLimitOfPreserves (R n) (c (n + 1)).isLimit)
                (F.isoWhiskerLeft (comparison R n)) j }
          naturality _ _ f := hom_ext fun n ↦ (c n).cone.π.naturality f } }
  isLimit := isLimitOfEvaluation fun n ↦ (c n).isLimit

@[simp]
lemma mapCone_limitConeOfEvaluation (c : ∀ n, LimitCone (F ⋙ evaluation R n)) (n : ℕ) :
    (evaluation R n).mapCone (limitConeOfEvaluation c).cone = (c n).cone := rfl

variable [∀ n, HasLimit (F ⋙ evaluation R n)]

lemma hasLimit_of_evaluation : HasLimit F :=
  HasLimit.mk (limitConeOfEvaluation (F := F) fun n ↦ getLimitCone (F ⋙ evaluation R n))

lemma preservesLimit_evaluation (n : ℕ) : PreservesLimit F (evaluation R n) :=
  preservesLimit_of_preserves_limit_cone
    (limitConeOfEvaluation (F := F) fun k ↦ getLimitCone (F ⋙ evaluation R k)).isLimit
    (limit.isLimit (F ⋙ evaluation R n))

end Diagram

section Shape

variable [∀ n, HasLimitsOfShape J (C n)] [∀ n, PreservesLimitsOfShape J (R n)]

instance : HasLimitsOfShape J (TowerSection R) where
  has_limit _ := hasLimit_of_evaluation

instance (n : ℕ) : PreservesLimitsOfShape J (evaluation R n) where
  preservesLimit := preservesLimit_evaluation n

end Shape

variable [∀ n, HasLimitsOfSize.{w, t} (C n)] [∀ n, PreservesLimitsOfSize.{w, t} (R n)]

instance : HasLimitsOfSize.{w, t} (TowerSection R) where

instance (n : ℕ) : PreservesLimitsOfSize.{w, t} (evaluation R n) where

end CategoryTheory.TowerSection
