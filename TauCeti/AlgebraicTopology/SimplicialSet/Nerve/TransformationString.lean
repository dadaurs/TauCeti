/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Strings of natural transformations and nerves

A string `Φ` of `n` composable natural transformations between functors `C ⥤ D` is a functor
`[n] × C ⥤ D`, and gives a map of nerves `N C ⊗ Δ[n] ⟶ N D`. For `n = 1` this is the homotopy
`CategoryTheory.NatTrans.nerveHomotopy`. The construction is natural in `[n]`, so that the faces of
the map for `n = 2` are the homotopies given by two natural transformations and their composite.

## Main definitions

* `CategoryTheory.ComposableArrows.nerveFamily`: the map `N C ⊗ Δ[n] ⟶ N D`.

## Main results

* `CategoryTheory.ComposableArrows.whiskerLeft_map_nerveFamily`: naturality in the simplex.
* `CategoryTheory.ComposableArrows.nerveFamily_mk₁`: the case of a single transformation.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

universe v u

namespace CategoryTheory.ComposableArrows

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The map `N C ⊗ Δ[n] ⟶ N D` given by a string of `n` natural transformations between functors
`C ⥤ D`. -/
noncomputable def nerveFamily {n : ℕ} (Φ : ComposableArrows (C ⥤ D) n) :
    (nerve C ⊗ Δ[n] : SSet.{max u v}) ⟶ nerve D where
  app _ := ↾fun x ↦ (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
    Functor.uncurry.obj Φ
  naturality _ _ _ := rfl

lemma nerveFamily_app {n : ℕ} (Φ : ComposableArrows (C ⥤ D) n) {m : SimplexCategoryᵒᵖ}
    (x : (nerve C ⊗ Δ[n] : SSet.{max u v}).obj m) :
    Φ.nerveFamily.app m x = (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
      Functor.uncurry.obj Φ :=
  (rfl)

/-- The map of nerves given by a string of natural transformations is natural in the simplex. -/
lemma whiskerLeft_map_nerveFamily {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (Φ : ComposableArrows (C ⥤ D) n) :
    nerve C ◁ stdSimplex.map f ≫ Φ.nerveFamily =
      nerveFamily (n := m) (f.toOrderHom.monotone.functor ⋙ Φ) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveFamily_app, nerveFamily_app]
  rfl

/-- The map of nerves given by a single natural transformation is the homotopy it induces. -/
lemma nerveFamily_mk₁ {F G : C ⥤ D} (η : F ⟶ G) :
    (mk₁ η).nerveFamily = η.nerveHomotopy.h := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [nerveFamily_app, NatTrans.nerveHomotopy_h_app]

/-- The first arrow of a pair of composable transformations gives the face opposite to `2`. -/
lemma whiskerLeft_δ_two_nerveFamily {F G H : C ⥤ D} (η : F ⟶ G) (θ : G ⟶ H) :
    nerve C ◁ stdSimplex.δ 2 ≫ (mk₂ η θ).nerveFamily = η.nerveHomotopy.h := by
  rw [← nerveFamily_mk₁]
  exact (whiskerLeft_map_nerveFamily _ _).trans
    (congrArg _ (ComposableArrows.ext₁ rfl rfl (by
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm)))

/-- The second arrow of a pair of composable transformations gives the face opposite to `0`. -/
lemma whiskerLeft_δ_zero_nerveFamily {F G H : C ⥤ D} (η : F ⟶ G) (θ : G ⟶ H) :
    nerve C ◁ stdSimplex.δ 0 ≫ (mk₂ η θ).nerveFamily = θ.nerveHomotopy.h := by
  rw [← nerveFamily_mk₁]
  exact (whiskerLeft_map_nerveFamily _ _).trans
    (congrArg _ (ComposableArrows.ext₁ rfl rfl (by
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm)))

/-- The composite of a pair of composable transformations gives the face opposite to `1`. -/
lemma whiskerLeft_δ_one_nerveFamily {F G H : C ⥤ D} (η : F ⟶ G) (θ : G ⟶ H) :
    nerve C ◁ stdSimplex.δ 1 ≫ (mk₂ η θ).nerveFamily = (η ≫ θ).nerveHomotopy.h := by
  rw [← nerveFamily_mk₁]
  exact (whiskerLeft_map_nerveFamily _ _).trans
    (congrArg _ (ComposableArrows.ext₁ rfl rfl (by
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm)))

/-- Whiskering a string of transformations with a functor into the source. -/
lemma nerveMap_whiskerRight_nerveFamily {B : Type u} [Category.{v} B] (K : B ⥤ C) {n : ℕ}
    (Φ : ComposableArrows (C ⥤ D) n) :
    nerveMap K ▷ _ ≫ Φ.nerveFamily =
      nerveFamily (n := n) (Φ ⋙ (Functor.whiskeringLeft B C D).obj K) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveFamily_app, nerveFamily_app]
  rfl

end CategoryTheory.ComposableArrows
