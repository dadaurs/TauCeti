/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.HasLimits
public import TauCeti.CategoryTheory.TowerSection.Basic

/-!
# Assembling right adjoints into a tower

A functor into a tower of categories is a right adjoint if its components are right
adjoints and its source admits sequential colimits. The left adjoint is computed on
a section as a colimit of its levels after applying the component left adjoints.
No hypothesis on the transition functors is needed.

This is a step in the ordinary categorical analogue of the colimit of the stages of
a Stefanich tower in Scholze, *Geometry and Higher Category Theory*, Definition 3.13.
-/

@[expose] public section

noncomputable section

universe v w u t

namespace CategoryTheory.TowerSection

open Limits

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  {D : Type t} [Category.{w} D] {G : D ⥤ TowerSection R} {F : ∀ n, C n ⥤ D}
  (a : ∀ n, F n ⊣ G ⋙ evaluation R n)

namespace LeftAdjoint

/-- The transition from one representing object to the next, obtained by restricting
the universal arrow of the higher level. -/
def transition (X : TowerSection R) (n : ℕ) :
    (F n).obj (X.obj n) ⟶ (F (n + 1)).obj (X.obj (n + 1)) :=
  ((a n).homEquiv _ _).symm
    ((X.step n).hom ≫ (R n).map ((a (n + 1)).unit.app (X.obj (n + 1))) ≫
      ((G.obj ((F (n + 1)).obj (X.obj (n + 1)))).step n).inv)

/-- Precomposition with the transition corresponds under adjunction to restriction. -/
lemma homEquiv_transition (X : TowerSection R) (n : ℕ) {Y : D}
    (f : (F (n + 1)).obj (X.obj (n + 1)) ⟶ Y) :
    (a n).homEquiv _ _ (transition a X n ≫ f) ≫ ((G.obj Y).step n).hom =
      (X.step n).hom ≫ (R n).map ((a (n + 1)).homEquiv _ _ f) := by
  rw [Adjunction.homEquiv_naturality_right, transition, Equiv.apply_symm_apply]
  have h := (G.map f).comm n
  erw [Category.assoc, ← h, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp, Adjunction.homEquiv_unit]
  rfl

/-- The sequence of representing objects associated to a section. -/
def diagram (X : TowerSection R) : ℕ ⥤ D :=
  Functor.ofSequence (X := fun n ↦ (F n).obj (X.obj n)) (transition a X)

@[simp]
lemma diagram_obj (X : TowerSection R) (n : ℕ) : (diagram a X).obj n = (F n).obj (X.obj n) := rfl

@[simp]
lemma diagram_map_succ (X : TowerSection R) (n : ℕ) :
    (diagram a X).map (homOfLE n.le_succ) = transition a X n :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- A morphism of sections determines a compatible cocone by taking adjuncts levelwise. -/
def cocone {X : TowerSection R} {Y : D} (u : X ⟶ G.obj Y) : Cocone (diagram a X) where
  pt := Y
  ι := NatTrans.ofSequence (fun n ↦ ((a n).homEquiv _ _).symm (u.app n)) (fun n ↦ by
    rw [diagram_map_succ]
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply ((a n).homEquiv _ _).injective
    apply (cancel_mono ((G.obj Y).step n).hom).mp
    erw [homEquiv_transition, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact u.comm n)

variable [HasColimitsOfShape ℕ D]

/-- Maps out of the colimit are precisely compatible families of maps to the levels
of the given right adjoint. -/
def homEquiv (X : TowerSection R) (Y : D) :
    (colimit (diagram a X) ⟶ Y) ≃ (X ⟶ G.obj Y) where
  toFun f :=
    { app n := (a n).homEquiv _ _ (colimit.ι (diagram a X) n ≫ f)
      comm n := by
        have e := homEquiv_transition a X n (colimit.ι (diagram a X) (n + 1) ≫ f)
        have h := colimit.w (diagram a X) (homOfLE n.le_succ)
        rw [diagram_map_succ] at h
        erw [← Category.assoc, h] at e
        exact e.symm }
  invFun u := colimit.desc _ (cocone a u)
  left_inv f := by
    apply colimit.hom_ext
    intro n
    rw [colimit.ι_desc]
    exact ((a n).homEquiv _ _).symm_apply_apply _
  right_inv u := by
    apply hom_ext
    intro n
    change (a n).homEquiv _ _ (colimit.ι (diagram a X) n ≫ colimit.desc _ (cocone a u)) = _
    erw [colimit.ι_desc]
    exact ((a n).homEquiv _ _).apply_symm_apply _

lemma homEquiv_naturality (X : TowerSection R) (Y Z : D) (g : Y ⟶ Z)
    (f : colimit (diagram a X) ⟶ Y) :
    homEquiv a X Z (f ≫ g) = homEquiv a X Y f ≫ G.map g := by
  apply hom_ext
  intro n
  change (a n).homEquiv _ _ (colimit.ι (diagram a X) n ≫ f ≫ g) =
    (a n).homEquiv _ _ (colimit.ι (diagram a X) n ≫ f) ≫ (G.map g).app n
  erw [← Category.assoc, Adjunction.homEquiv_naturality_right]
  rfl

end LeftAdjoint

variable [HasColimitsOfShape ℕ D]

/-- The left adjoint obtained by taking sequential colimits of the component left adjoints. -/
def leftAdjointOfEvaluation : TowerSection R ⥤ D :=
  Adjunction.leftAdjointOfEquiv (G := G) (LeftAdjoint.homEquiv a)
    (LeftAdjoint.homEquiv_naturality a)

/-- The adjunction assembled from the evaluation adjunctions. -/
def adjunctionOfEvaluation : leftAdjointOfEvaluation a ⊣ G :=
  Adjunction.adjunctionOfEquivLeft (G := G) (LeftAdjoint.homEquiv a)
    (LeftAdjoint.homEquiv_naturality a)

/-- Right adjointness is detected at the individual levels of a tower, provided that
the source category admits sequential colimits. -/
lemma isRightAdjoint_of_evaluation (G : D ⥤ TowerSection R)
    [∀ n, (G ⋙ evaluation R n).IsRightAdjoint] : G.IsRightAdjoint :=
  (adjunctionOfEvaluation (G := G)
    (fun n ↦ Adjunction.ofIsRightAdjoint (G ⋙ evaluation R n))).isRightAdjoint

end CategoryTheory.TowerSection
