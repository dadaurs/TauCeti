/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal.NatTrans

/-!
# The comparison isomorphisms of a monoidal pseudofunctor along commutative squares

Let `F : LocallyDiscrete B ⥤ᵖ Cat` be a monoidal pseudofunctor (`Pseudofunctor.IsMonoidal`). For a
commutative square `t ≫ r = l ≫ b` in `LocallyDiscrete B` there is an isomorphism
`F.map t ⋙ F.map r ≅ F.map l ⋙ F.map b`, `Pseudofunctor.isoMapOfCommSq`. This file shows that it is
a monoidal natural transformation. If `B = Cᵒᵖ`, the functors `F.map f` are pullback functors, and
the statement says that base change along a commutative square is compatible with tensor products.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type*} [Category* B] (F : LocallyDiscrete B ⥤ᵖ Cat)
  [∀ X, MonoidalCategory (F.obj X)] [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]
  [F.IsMonoidal] {W X Y Z : LocallyDiscrete B} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
  (sq : CommSq t l r b)

/-- The isomorphism `F.map t ⋙ F.map r ≅ F.map l ⋙ F.map b` attached to a commutative square is
monoidal if the pseudofunctor `F` is. -/
instance isMonoidal_toNatIso_isoMapOfCommSq_hom :
    NatTrans.IsMonoidal (F₁ := (F.map t).toFunctor ⋙ (F.map r).toFunctor)
      (F₂ := (F.map l).toFunctor ⋙ (F.map b).toFunctor)
      (Cat.Hom.toNatIso (F.isoMapOfCommSq sq)).hom := by
  let e₁ : (F.map (t ≫ r)).toFunctor ≅ (F.map t).toFunctor ⋙ (F.map r).toFunctor :=
    Cat.Hom.toNatIso (F.mapComp' t r (t ≫ r) rfl)
  let e₂ : (F.map (t ≫ r)).toFunctor ≅ (F.map l).toFunctor ⋙ (F.map b).toFunctor :=
    Cat.Hom.toNatIso (F.mapComp' l b (t ≫ r) sq.w.symm)
  have : NatTrans.IsMonoidal e₁.hom := F.isMonoidal_mapComp'_hom t r _ rfl
  have : NatTrans.IsMonoidal e₂.hom := F.isMonoidal_mapComp'_hom l b _ sq.w.symm
  rw [F.isoMapOfCommSq_eq sq (t ≫ r) rfl]
  exact inferInstanceAs (NatTrans.IsMonoidal (e₁.inv ≫ e₂.hom))

/-- The inverse of the isomorphism attached to a commutative square is monoidal. -/
private lemma isMonoidal_toNatIso_isoMapOfCommSq_inv :
    NatTrans.IsMonoidal (F₁ := (F.map l).toFunctor ⋙ (F.map b).toFunctor)
      (F₂ := (F.map t).toFunctor ⋙ (F.map r).toFunctor)
      (Cat.Hom.toNatIso (F.isoMapOfCommSq sq)).inv := by
  let e : (F.map t).toFunctor ⋙ (F.map r).toFunctor ≅ (F.map l).toFunctor ⋙ (F.map b).toFunctor :=
    Cat.Hom.toNatIso (F.isoMapOfCommSq sq)
  exact inferInstanceAs (NatTrans.IsMonoidal e.inv)

/-- The inverse of the isomorphism attached to a commutative square, at the unit object, is
compatible with the unit comparisons. -/
@[reassoc]
lemma ε_comp_map_ε_comp_isoMapOfCommSq_inv_app :
    ε (F.map b).toFunctor ≫ (F.map b).toFunctor.map (ε (F.map l).toFunctor) ≫
        (F.isoMapOfCommSq sq).inv.toNatTrans.app (𝟙_ _) =
      ε (F.map r).toFunctor ≫ (F.map r).toFunctor.map (ε (F.map t).toFunctor) := by
  simpa using (F.isMonoidal_toNatIso_isoMapOfCommSq_inv sq).unit

/-- The inverse of the isomorphism attached to a commutative square, at a tensor product, is
compatible with the tensor comparisons. -/
@[reassoc]
lemma μ_comp_map_μ_comp_isoMapOfCommSq_inv_app (M N : F.obj W) :
    μ (F.map b).toFunctor _ _ ≫ (F.map b).toFunctor.map (μ (F.map l).toFunctor M N) ≫
        (F.isoMapOfCommSq sq).inv.toNatTrans.app (M ⊗ N) =
      ((F.isoMapOfCommSq sq).inv.toNatTrans.app M ⊗ₘ
          (F.isoMapOfCommSq sq).inv.toNatTrans.app N) ≫
        μ (F.map r).toFunctor _ _ ≫ (F.map r).toFunctor.map (μ (F.map t).toFunctor M N) := by
  simpa using (F.isMonoidal_toNatIso_isoMapOfCommSq_inv sq).tensor M N

end CategoryTheory.Pseudofunctor
