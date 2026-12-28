/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.Approximation

/-!
# Density of the stage embeddings

Restricting a functor out of a tower to the stages gives a pseudococone on the
sequence of left adjoints. If `F` preserves the colimits of the approximation
sequences, then natural transformations from `F` to any `G` correspond bijectively
to modifications between their restrictions.

This proves the fully faithful part of the ordinary categorical analogue of the
colimit description of Stefanich rings in Scholze, *Geometry and Higher Category
Theory*, Definition 3.13.
-/

@[expose] public section

noncomputable section

universe v w u t

namespace CategoryTheory.TowerSection

open Limits CategoryTheory.Functor

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (adj : ∀ n, L n ⊣ R n) [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  (D : Type t) [Category.{w} D]

variable (L) in
/-- Pseudococones on a sequence, with modifications as morphisms. -/
abbrev Pseudococone :=
  TowerSection (C := fun n ↦ C n ⥤ D) (fun n ↦ (whiskeringLeft _ _ D).obj (L n))

/-- Restrict along the stage embeddings, with comparison induced by their factorization. -/
@[simps]
def toPseudococone : (TowerSection R ⥤ D) ⥤ Pseudococone L D where
  obj F :=
    { obj n := insertAt adj n ⋙ F
      step n := isoWhiskerRight (insertAtSuccIso adj n).symm F }
  map α :=
    { app n := whiskerLeft (insertAt adj n) α
      comm n := NatTrans.ext (funext fun A ↦ α.naturality ((insertAtSuccIso adj n).inv.app A)) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {D} {F G : TowerSection R ⥤ D}
  (α : (toPseudococone adj D).obj F ⟶ (toPseudococone adj D).obj G)

/-- A modification is natural for the transitions between successive approximations. -/
@[reassoc]
lemma approximationMap_naturality (X : TowerSection R) (n : ℕ) :
    F.map ((approximationMap adj n).app X) ≫ (α.app (n + 1)).app (X.obj (n + 1)) =
      (α.app n).app (X.obj n) ≫ G.map ((approximationMap adj n).app X) := by
  have h₁ : F.map ((insertAtSuccIso adj n).inv.app (X.obj n)) ≫
      (α.app (n + 1)).app ((L n).obj (X.obj n)) =
      (α.app n).app (X.obj n) ≫ G.map ((insertAtSuccIso adj n).inv.app (X.obj n)) :=
    NatTrans.congr_app (α.comm n) (X.obj n)
  have h₂ : F.map ((insertAt adj (n + 1)).map ((stepAdjunct adj n).app X)) ≫
      (α.app (n + 1)).app (X.obj (n + 1)) =
      (α.app (n + 1)).app ((L n).obj (X.obj n)) ≫
        G.map ((insertAt adj (n + 1)).map ((stepAdjunct adj n).app X)) :=
    (α.app (n + 1)).naturality ((stepAdjunct adj n).app X)
  erw [approximationMap_app, F.map_comp, G.map_comp, Category.assoc,
    h₂, ← Category.assoc, h₁, Category.assoc]
  rfl

/-- The cocone over the image of an approximation sequence supplied by a modification. -/
def descentCocone (X : TowerSection R) : Cocone ((approximation adj).flip.obj X ⋙ F) where
  pt := G.obj X
  ι := NatTrans.ofSequence (fun n ↦
    (α.app n).app (X.obj n) ≫ G.map ((insertAtAdjunction adj n).counit.app X)) (fun n ↦ by
      have e := NatTrans.congr_app (approximationMap_counit adj n) X
      rw [NatTrans.comp_app] at e
      dsimp only [Functor.comp_map, Functor.flip_obj_map, Functor.const_obj_map]
      erw [approximation_map_succ, Category.comp_id, ← Category.assoc,
        approximationMap_naturality, Category.assoc, ← Functor.map_comp, e])

variable [∀ X, PreservesColimit ((approximation adj).flip.obj X) F]

/-- Descend a modification at an individual section by the universal property of the
preserved approximation colimit. -/
def descentApp (X : TowerSection R) : F.obj X ⟶ G.obj X :=
  (isColimitOfPreserves F (isColimitApproximationAt adj X)).desc (descentCocone adj α X)

@[reassoc (attr := simp)]
lemma descentApp_fac (X : TowerSection R) (n : ℕ) :
    F.map ((insertAtAdjunction adj n).counit.app X) ≫ descentApp adj α X =
      (α.app n).app (X.obj n) ≫ G.map ((insertAtAdjunction adj n).counit.app X) :=
  (isColimitOfPreserves F (isColimitApproximationAt adj X)).fac (descentCocone adj α X) n

/-- Extend a compatible family of natural transformations on the individual stages. -/
@[simps]
def descent : F ⟶ G where
  app := descentApp adj α
  naturality X Y f := by
    apply (isColimitOfPreserves F (isColimitApproximationAt adj X)).hom_ext
    intro n
    change F.map ((insertAtAdjunction adj n).counit.app X) ≫ F.map f ≫ descentApp adj α Y =
      F.map ((insertAtAdjunction adj n).counit.app X) ≫ descentApp adj α X ≫ G.map f
    have e : (insertAt adj n).map (f.app n) ≫ (insertAtAdjunction adj n).counit.app Y =
        (insertAtAdjunction adj n).counit.app X ≫ f :=
      (insertAtAdjunction adj n).counit.naturality f
    have e' : F.map ((insertAt adj n).map (f.app n)) ≫ (α.app n).app (Y.obj n) =
        (α.app n).app (X.obj n) ≫ G.map ((insertAt adj n).map (f.app n)) :=
      (α.app n).naturality (f.app n)
    erw [← Category.assoc, ← F.map_comp, ← e, F.map_comp, Category.assoc, descentApp_fac,
      ← Category.assoc, e', Category.assoc, ← G.map_comp, e, G.map_comp,
      descentApp_fac_assoc, Category.assoc]
    rfl

/-- Restriction and descent are inverse on natural transformations. -/
lemma descent_restrict (β : F ⟶ G) :
    descent adj ((toPseudococone adj D).map β) = β := by
  apply NatTrans.ext
  funext X
  apply (isColimitOfPreserves F (isColimitApproximationAt adj X)).hom_ext
  intro n
  exact (descentApp_fac adj _ X n).trans (β.naturality _).symm

/-- Restriction of a descended transformation recovers the original modification. -/
lemma restrict_descent : (toPseudococone adj D).map (descent adj α) = α := by
  apply hom_ext
  intro n
  apply NatTrans.ext
  funext A
  let X := (insertAt adj n).obj A
  let f := (insertAtAdjunction adj n).counit.app X
  have hf : IsIso f := by
    change IsIso ((insertAtAdjunction adj n).counit.app ((insertAt adj n).obj A))
    infer_instance
  have e := (α.app n).naturality ((insertAt adj n).preimage
    (show (insertAt adj n).obj (X.obj n) ⟶ (insertAt adj n).obj A from f))
  change F.map ((insertAt adj n).map _) ≫ (α.app n).app A =
      (α.app n).app (X.obj n) ≫ G.map ((insertAt adj n).map _) at e
  erw [Functor.map_preimage] at e
  apply (cancel_epi (F.map f)).mp
  exact (descentApp_fac adj α X n).trans e.symm

/-- The stage embeddings determine all natural transformations out of a functor preserving
the approximation colimits. No colimit preservation condition on `G` is needed. -/
def restrictionHomEquiv :
    (F ⟶ G) ≃ ((toPseudococone adj D).obj F ⟶ (toPseudococone adj D).obj G) where
  toFun := (toPseudococone adj D).map
  invFun α := descent adj α
  left_inv β := descent_restrict adj β
  right_inv α := restrict_descent adj α

/-- It suffices to check equality of transformations on the inserted objects. -/
lemma natTrans_ext_insertAt {β γ : F ⟶ G}
    (h : ∀ n A, β.app ((insertAt adj n).obj A) = γ.app ((insertAt adj n).obj A)) : β = γ :=
  (restrictionHomEquiv adj (F := F) (G := G)).injective
    (hom_ext fun n ↦ NatTrans.ext (funext (h n)))

/-- Restriction is fully faithful on any full subcategory of functors preserving
the sequential colimits of their source's approximation diagrams. -/
def fullyFaithfulToPseudococone (P : ObjectProperty (TowerSection R ⥤ D))
    (hP : ∀ F, P F → ∀ X, PreservesColimit ((approximation adj).flip.obj X) F) :
    (P.ι ⋙ toPseudococone adj D).FullyFaithful where
  preimage {F G} β :=
    have := hP F.obj F.property
    ObjectProperty.homMk (descent adj (F := F.obj) (G := G.obj) β)
  map_preimage {F G} β :=
    have := hP F.obj F.property
    restrict_descent adj (F := F.obj) (G := G.obj) β
  preimage_map {F _} β :=
    have := hP F.obj F.property
    P.hom_ext (descent_restrict adj β.hom)

end CategoryTheory.TowerSection
