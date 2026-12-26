/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Duals in an inserter

Let `F G : C ⥤ D` be strong monoidal functors and let `(X, a : F X ⟶ G X)` be an object of the
inserter `CategoryTheory.Inserter F G` whose structure map `a` is invertible. If `X` has a right
dual `Y` in `C`, then `F Y` is a right dual of `F X` and `G Y` is one of `G X`, and the mate of
`a⁻¹ : G X ⟶ F X` is a morphism `F Y ⟶ G Y`. With this structure map `Y` is a right dual of
`(X, a)` in the inserter, with the evaluation and the coevaluation of `C`. The structure map of
the dual is again invertible.

## Main definitions

* `CategoryTheory.Inserter.rightDual X Y`: the object `Y` with the mate of `a⁻¹`.
* `CategoryTheory.Inserter.exactPairing X Y`: the exact pairing of `X` with
  `CategoryTheory.Inserter.rightDual X Y`.
-/

public section

noncomputable section

namespace CategoryTheory.Inserter

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open ExactPairing

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

variable (X : Inserter F G) [IsIso X.hom] (Y : C) [ExactPairing X.obj Y]

/-- The dual of an object `(X, a)` of the inserter with `a` invertible: a right dual `Y` of `X` with
the mate `F Y ⟶ G Y` of `a⁻¹ : G X ⟶ F X`. -/
@[expose] def rightDual : Inserter F G where
  obj := Y
  hom := rightMate (G.mapExactPairing X.obj Y) (F.mapExactPairing X.obj Y) (inv X.hom)

@[simp] theorem rightDual_obj : (rightDual X Y).obj = Y := (rfl)

theorem rightDual_hom : (rightDual X Y).hom =
    rightMate (G.mapExactPairing X.obj Y) (F.mapExactPairing X.obj Y) (inv X.hom) := (rfl)

instance : IsIso (rightDual X Y).hom :=
  ⟨rightMate (F.mapExactPairing X.obj Y) (G.mapExactPairing X.obj Y) X.hom,
    (comp_rightMate _ _ _ _ _).symm.trans <|
      (congrArg (rightMate _ _) (IsIso.hom_inv_id X.hom)).trans (rightMate_id _),
    (comp_rightMate _ _ _ _ _).symm.trans <|
      (congrArg (rightMate _ _) (IsIso.inv_hom_id X.hom)).trans (rightMate_id _)⟩

/-- The evaluation of the exact pairing in `C` commutes with the structure maps. -/
theorem evaluation_comm :
    F.map (ε_ X.obj Y) ≫ η F ≫ ε G =
      (δ F Y X.obj ≫ (rightMate (G.mapExactPairing X.obj Y) (F.mapExactPairing X.obj Y)
        (inv X.hom) ⊗ₘ X.hom) ≫ μ G Y X.obj) ≫ G.map (ε_ X.obj Y) := by
  have h := rightMate_comp_evaluation (G.mapExactPairing X.obj Y) (F.mapExactPairing X.obj Y)
    (inv X.hom)
  rw [Functor.mapExactPairing_evaluation, Functor.mapExactPairing_evaluation] at h
  rw [← cancel_mono (η G), tensorHom_def']
  simp only [Category.assoc, ε_η, Category.comp_id]
  rw [h, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id]
  simp

/-- The coevaluation of the exact pairing in `C` commutes with the structure maps. -/
theorem coevaluation_comm :
    F.map (η_ X.obj Y) ≫ δ F X.obj Y ≫ (X.hom ⊗ₘ rightMate (G.mapExactPairing X.obj Y)
        (F.mapExactPairing X.obj Y) (inv X.hom)) ≫ μ G X.obj Y =
      (η F ≫ ε G) ≫ G.map (η_ X.obj Y) := by
  have h := coevaluation_comp_rightMate (G.mapExactPairing X.obj Y) (F.mapExactPairing X.obj Y)
    (inv X.hom)
  rw [Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_coevaluation] at h
  simp only [Category.assoc] at h
  rw [← cancel_epi (ε F), tensorHom_def']
  simp only [Category.assoc, ε_η_assoc]
  rw [reassoc_of% h, ← comp_whiskerRight_assoc, IsIso.inv_hom_id]
  simp

/-- An object `(X, a)` of the inserter with `a` invertible has a right dual as soon as `X` has one,
with the same evaluation and coevaluation. -/
instance exactPairing : ExactPairing X (rightDual X Y) where
  coevaluation' := ⟨η_ X.obj Y, coevaluation_comm X Y⟩
  evaluation' := ⟨ε_ X.obj Y, evaluation_comm X Y⟩
  coevaluation_evaluation' := hom_ext (ExactPairing.coevaluation_evaluation X.obj Y)
  evaluation_coevaluation' := hom_ext (ExactPairing.evaluation_coevaluation X.obj Y)

@[simp] theorem exactPairing_evaluation_hom : (ε_ X (rightDual X Y)).hom = ε_ X.obj Y := (rfl)

@[simp] theorem exactPairing_coevaluation_hom : (η_ X (rightDual X Y)).hom = η_ X.obj Y := (rfl)

end CategoryTheory.Inserter
