/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Edge

/-!
# Exchanging the two variables of a relative path

A path in the core between diagrams on a product can be viewed in either
order of the two diagram variables. Under this exchange, being constant
after restriction in the outer variable becomes being constant after
postcomposition by the corresponding restriction map.
-/

public section

open CategoryTheory Simplicial MonoidalClosed MonoidalCategory

universe u v

namespace CategoryTheory.MonoidalClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalClosed C] {A B K Z Q : C}

lemma uncurry_uncurry_comp_ihomCompIhomIso_hom_app (g : Z ⟶ (ihom K).obj ((ihom B).obj Q)) :
    uncurry (uncurry (g ≫ (ihomCompIhomIso B K).hom.app Q)) =
      (α_ K B Z).inv ≫ (β_ K B).hom ▷ Z ≫ (α_ B K Z).hom ≫ uncurry (uncurry g) := by
  rw [ihomCompIhomIso_hom_app, uncurry_natural_left, uncurry_natural_left, uncurry_curry,
    uncurry_curry, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← uncurry_eq, ← uncurry_eq]

/-- Exchange turns restriction of the target diagrams into restriction in
the outer variable. -/
lemma ihom_map_pre_app_comp_ihomCompIhomIso_hom_app (i : A ⟶ B) (K Q : C) :
    (ihom K).map ((pre i).app Q) ≫ (ihomCompIhomIso A K).hom.app Q =
      (ihomCompIhomIso B K).hom.app Q ≫ (pre i).app ((ihom K).obj Q) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCompIhomIso_hom_app, uncurry_pre_app, uncurry_natural_left,
    uncurry_ihom_map, uncurry_pre_app, ihomCompIhomIso_hom_app, uncurry_curry,
    uncurry_curry, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← uncurry_eq]

end CategoryTheory.MonoidalClosed

namespace SSet.diagramCore

variable {A B K Q : SSet.{u}}

/-- The internal exchange isomorphism on the cores of the diagram quasicategories. -/
noncomputable def exchange (B K Q : SSet.{u}) :
    ((ihom K).obj ((ihom B).obj Q)).core.toSSet ≅
      ((ihom B).obj ((ihom K).obj Q)).core.toSSet :=
  SSet.coreFunctor.mapIso ((ihomCompIhomIso B K).app Q)

lemma vertex_exchange (g : K ⟶ (ihom B).obj Q) :
    vertex g ≫ (exchange B K Q).hom = vertex (ihomSwapEquiv B K Q g) := by
  let s : (ihom K).obj ((ihom B).obj Q) ⟶ (ihom B).obj ((ihom K).obj Q) :=
    (ihomCompIhomIso B K).hom.app Q
  change vertex g ≫ core.map s = _
  rw [← cancel_mono ((ihom B).obj ((ihom K).obj Q)).core.ι, Category.assoc, core.map_ι,
    ← Category.assoc, vertex_ι, vertex_ι, yonedaEquiv_symm_comp]
  exact congrArg yonedaEquiv.symm (ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm g)

lemma exchange_naturality (i : A ⟶ B) (K Q : SSet.{u}) :
    core.map ((ihom K).map ((pre i).app Q)) ≫ (exchange A K Q).hom =
      (exchange B K Q).hom ≫ core.map ((pre i).app ((ihom K).obj Q)) :=
  (core.map_comp _ _).symm.trans
    ((congrArg core.map (ihom_map_pre_app_comp_ihomCompIhomIso_hom_app i K Q)).trans
      (core.map_comp _ _))

/-- A relative path between exchanged diagrams is exactly a comparison
in the original diagram core over the restriction map. -/
theorem hasRelativeCorePath_ihomSwapEquiv_iff (i : A ⟶ B) (a : K ⟶ (ihom A).obj Q)
    (v w : K ⟶ (ihom B).obj Q) :
    HasRelativeCorePath i (ihomSwapEquiv A K Q a) (ihomSwapEquiv B K Q v)
      (ihomSwapEquiv B K Q w) ↔
    ∃ H : Δ[1] ⟶ ((ihom K).obj ((ihom B).obj Q)).core,
      stdSimplex.δ 1 ≫ H = vertex v ∧ stdSimplex.δ 0 ≫ H = vertex w ∧
      H ≫ core.map ((ihom K).map ((pre i).app Q)) =
        stdSimplex.isTerminalObj₀.from _ ≫ vertex a := by
  constructor
  · rintro ⟨H, h₀, h₁, he⟩
    refine ⟨H ≫ (exchange B K Q).inv, ?_, ?_, ?_⟩
    · rw [← Category.assoc, h₀, Iso.comp_inv_eq, vertex_exchange]
    · rw [← Category.assoc, h₁, Iso.comp_inv_eq, vertex_exchange]
    · rw [← cancel_mono (exchange A K Q).hom, Category.assoc, exchange_naturality,
        Category.assoc, Iso.inv_hom_id_assoc, he, Category.assoc, vertex_exchange]
  · rintro ⟨H, h₀, h₁, he⟩
    refine ⟨H ≫ (exchange B K Q).hom, ?_, ?_, ?_⟩
    · rw [← Category.assoc, h₀, vertex_exchange]
    · rw [← Category.assoc, h₁, vertex_exchange]
    · rw [Category.assoc, ← exchange_naturality, ← Category.assoc, he, Category.assoc,
        vertex_exchange]

end SSet.diagramCore
