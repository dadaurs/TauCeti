/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Monad.Limits
public import TauCeti.CategoryTheory.TowerSection.RelativeInsertion

/-!
# Colimits in the relative essential image

For a diagram of arrows inserted at a fixed level `k`, the colimit exists exactly when
the diagram evaluated at `k` has a colimit. Evaluation preserves this particular colimit,
which again comes from level `k`. No cocompleteness or colimit preservation at unrelated
levels is assumed. This supplies the ordinary categorical closure under colimits in
Scholze, *Geometry and Higher Category Theory*, Proposition 6.6.
-/

@[expose] public section

universe v w u t v' u'

namespace CategoryTheory

open Limits

namespace Adjunction

variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.Full] [L.Faithful]
  {J : Type u'} [Category.{v'} J] {F : J ⥤ D}

/-- The counit is a natural isomorphism on any diagram valued in the essential image. -/
noncomputable def counitIsoOfMemEssImage (hF : ∀ j, L.essImage (F.obj j)) :
    (F ⋙ R) ⋙ L ≅ F :=
  NatIso.ofComponents (fun j ↦
    have := adj.isIso_counit_app_iff_mem_essImage.mpr (hF j)
    asIso (adj.counit.app (F.obj j))) fun f ↦ adj.counit_naturality (F.map f)

include adj

/-- A diagram in the image of a fully faithful left adjoint admits a colimit if and only if
its image by the right adjoint does. -/
lemma hasColimit_iff_of_mem_essImage (hF : ∀ j, L.essImage (F.obj j)) :
    HasColimit F ↔ HasColimit (F ⋙ R) := by
  let : Coreflective L := .mk R adj
  let e := adj.counitIsoOfMemEssImage hF
  constructor
  · intro h
    have := hasColimit_of_iso e
    exact hasColimit_of_coreflective (F ⋙ R) L
  · intro h
    exact hasColimit_of_iso e.symm

/-- The right adjoint preserves colimits of diagrams in the essential image. -/
lemma preservesColimit_of_mem_essImage (hF : ∀ j, L.essImage (F.obj j)) :
    PreservesColimit F R := by
  apply PreservesColimit.mk'
  intro h
  have := adj.isLeftAdjoint
  have := (adj.hasColimit_iff_of_mem_essImage hF).mp h
  have : PreservesColimit (F ⋙ R) (L ⋙ R) :=
    preservesColimit_of_natIso _ (asIso adj.unit)
  have : PreservesColimit ((F ⋙ R) ⋙ L) R :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit (F ⋙ R)))
      (isColimitOfPreserves (L ⋙ R) (colimit.isColimit (F ⋙ R)))
  exact preservesColimit_of_iso_diagram R (adj.counitIsoOfMemEssImage hF)

/-- A fully faithful left adjoint has essential image closed under every existing colimit,
without requiring colimits of this shape in its source. -/
lemma isClosedUnderColimitsOfShape_essImage (J : Type u') [Category.{v'} J] :
    L.essImage.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    have := adj.isLeftAdjoint
    have := adj.preservesColimit_of_mem_essImage p.prop_diag_obj
    exact ⟨R.obj X, ⟨IsColimit.coconePointsIsoOfNatIso
      (isColimitOfPreserves L (isColimitOfPreserves R p.isColimit)) p.isColimit
      (adj.counitIsoOfMemEssImage p.prop_diag_obj)⟩⟩

end Adjunction

namespace TowerSection

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  {L : ∀ n, C n ⥤ C (n + 1)} (adj : ∀ n, L n ⊣ R n)
  [∀ n, HasPushouts (C (n + 1))] [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  {A : TowerSection R}
  [∀ n (Y : Under ((R n).obj (A.obj (n + 1)))),
    PreservesColimit (span ((L n).map Y.hom) ((adj n).counit.app (A.obj (n + 1)))) (R n)]
  {J : Type u'} [Category.{v'} J] {F : J ⥤ Under A} {k : ℕ}

instance (k : ℕ) : (A.relativeInsertAt adj k).IsLeftAdjoint :=
  (A.relativeInsertAtAdjunction adj k).isLeftAdjoint

/-- Existence of a colimit of relatively inserted arrows can be decided at their common level. -/
lemma hasColimit_iff_relativeInsertAt
    (hF : ∀ j, (A.relativeInsertAt adj k).essImage (F.obj j)) :
    HasColimit F ↔ HasColimit (F ⋙ Under.post (evaluation R k)) :=
  (A.relativeInsertAtAdjunction adj k).hasColimit_iff_of_mem_essImage hF

/-- Evaluation preserves a colimit of arrows in the relative essential image at its level. -/
lemma preservesColimit_underPost_evaluation
    (hF : ∀ j, (A.relativeInsertAt adj k).essImage (F.obj j)) :
    PreservesColimit F (Under.post (evaluation R k)) :=
  (A.relativeInsertAtAdjunction adj k).preservesColimit_of_mem_essImage hF

/-- Closure of the relative essential image under existing colimits of every shape. -/
instance (k : ℕ) (J : Type u') [Category.{v'} J] :
    (A.relativeInsertAt adj k).essImage.IsClosedUnderColimitsOfShape J :=
  (A.relativeInsertAtAdjunction adj k).isClosedUnderColimitsOfShape_essImage J

end TowerSection

end CategoryTheory
