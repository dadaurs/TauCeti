/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.OneTriangle
import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict
import TauCeti.CategoryTheory.Bicategory.Strict.Basic

/-!
# Adjunctions of quasicategories from one triangle identity

Let `F : C ⟶ D` and `G : D ⟶ C` be functors of quasicategories with a unit and a counit, given as
homotopies. If the triangle identity for `G` holds, and the composite `F c ⟶ F G F c ⟶ F c` is an
equivalence for every object `c`, then `F` is left adjoint to `G`. The second triangle identity
follows, as the endomorphism `F ⟶ F G F ⟶ F` is idempotent. This is convenient for constructions in
which one triangle identity holds strictly and the other one is only a statement about objects.

## Main definitions

* `CategoryTheory.Bicategory.Adjunction.ofHomotopiesOfIsIso`: the adjunction.
-/

public section

universe u

open CategoryTheory SSet SSet.QCat SSet.Homotopy

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
  (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))

open Bicategory in
private lemma isIso_leftZigzag
    (hl : ∀ c, IsIso (HomotopyCategory.homMk ((H.component c).map F.hom) ≫
      HomotopyCategory.homMk (J.component (F.hom.app _ c)))) :
    IsIso (leftZigzag (homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H)
      (homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J)) := by
  have h₁ := homotopyClass₂_postcomp (f := 𝟙 C) (g := F ≫ G) H F
  have h₂ := homotopyClass₂_precomp (f := G ≫ F) (g := 𝟙 D) J F
  suffices IsIso (homotopyClass₂ (f := F) (g := F ≫ G ≫ F) (H.postcomp F.hom) ≫
      homotopyClass₂ (f := F ≫ G ≫ F) (g := F) (J.precomp F.hom)) by
    -- The bicategory and underlying category instances agree after unfolding.
    erw [leftZigzag_eq, associator_hom_eq_id, ← h₁, ← h₂]
    have hc := congrArg (homotopyClass₂ (f := F) (g := F ≫ G ≫ F) (H.postcomp F.hom) ≫ ·)
      (Category.id_comp (homotopyClass₂ (f := F ≫ G ≫ F) (g := F) (J.precomp F.hom)))
    exact hc ▸ this
  obtain ⟨N, hN⟩ := homotopyClass₂_surjective
    (homotopyClass₂ (f := F) (g := F ≫ G ≫ F) (H.postcomp F.hom) ≫
      homotopyClass₂ (f := F ≫ G ≫ F) (g := F) (J.precomp F.hom))
  rw [← hN, isIso_homotopyClass₂_iff_forall]
  intro c
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have h := homMk_component_comp_homMk_component_eq _ _ _
    ((homotopyClass₂_comp_eq_iff _ _ _).1 hN.symm) c
  have h₃ := (congrArg₂ (fun a b ↦ HomotopyCategory.homMk a ≫ HomotopyCategory.homMk b)
    (H.component_postcomp F.hom c) (J.component_precomp F.hom c)).symm.trans h
  exact h₃ ▸ hl c

open Bicategory in
/-- An adjunction of quasicategories from homotopies that represent the unit and the counit, satisfy
the triangle identity for the right adjoint, and for which the composites `F c ⟶ F G F c ⟶ F c` are
equivalences. -/
noncomputable def ofHomotopiesOfIsIso
    (hl : ∀ c, IsIso (HomotopyCategory.homMk ((H.component c).map F.hom) ≫
      HomotopyCategory.homMk (J.component (F.hom.app _ c))))
    (hr : homotopyClass₂ (f := G) (g := G ≫ F ≫ G) (H.precomp G.hom) ≫
      homotopyClass₂ (f := G ≫ F ≫ G) (g := G) (J.postcomp G.hom) = 𝟙 G) :
    Bicategory.Adjunction F G :=
  have := isIso_leftZigzag H J hl
  ofIsIsoLeftZigzag (homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H)
    (homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J) (by
      have h₁ := homotopyClass₂_precomp (f := 𝟙 C) (g := F ≫ G) H G
      have h₂ := homotopyClass₂_postcomp (f := G ≫ F) (g := 𝟙 D) J G
      -- The strict unitors are definitional for QCat.
      refine Eq.trans ?_ (Strict.rightUnitor_hom_comp_leftUnitor_inv G).symm
      -- The bicategory and underlying category instances agree after unfolding.
      erw [rightZigzag_eq, associator_inv_eq_id, ← h₁, ← h₂]
      exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans hr)

/-- The unit of `CategoryTheory.Bicategory.Adjunction.ofHomotopiesOfIsIso` is represented by the
first homotopy. -/
@[simp]
lemma ofHomotopiesOfIsIso_unit (hl) (hr) :
    (ofHomotopiesOfIsIso (F := F) (G := G) H J hl hr).unit =
      homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H :=
  have := isIso_leftZigzag H J hl
  ofIsIsoLeftZigzag_unit _ _ _

/-- The counit of `CategoryTheory.Bicategory.Adjunction.ofHomotopiesOfIsIso` is represented by the
second homotopy. -/
@[simp]
lemma ofHomotopiesOfIsIso_counit (hl) (hr) :
    (ofHomotopiesOfIsIso (F := F) (G := G) H J hl hr).counit =
      homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J :=
  have := isIso_leftZigzag H J hl
  ofIsIsoLeftZigzag_counit _ _ _

end CategoryTheory.Bicategory.Adjunction
