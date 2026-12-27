/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# The canonical cover by a separator

Let `G` be an object of a locally `w`-small category `C` with `w`-small coproducts. Every object `X`
receives the map `∐_{G ⟶ X} G ⟶ X` whose component at a morphism `f : G ⟶ X` is `f`. It is natural in
`X` (`CategoryTheory.separatorCoverπ`), and when `G` is a separator it is an epimorphism
(`CategoryTheory.IsSeparator.epi_separatorCoverπ_app`).

If `C` is large, the morphisms `G ⟶ X` do not form a `w`-small type, so the coproduct is indexed
by a `w`-small model of it.
-/

public section

universe w

open CategoryTheory Limits Opposite

namespace CategoryTheory

variable {C : Type*} [Category* C] [LocallySmall.{w} C] [HasCoproducts.{w} C] (G : C)

/-- The functor `X ↦ ∐_{G ⟶ X} G`. -/
noncomputable abbrev separatorCover : C ⥤ C :=
  shrinkCoyoneda.{w}.obj (op G) ⋙ sigmaConst.{w}.obj G

/-- The natural map `∐_{G ⟶ X} G ⟶ X` whose component at `f : G ⟶ X` is `f`. -/
noncomputable def separatorCoverπ : separatorCover.{w} G ⟶ 𝟭 C where
  app X := Sigma.desc fun f ↦ shrinkCoyonedaObjObjEquiv f
  naturality X Y a := by
    refine Sigma.hom_ext _ _ fun f ↦ ?_
    simpa using shrinkCoyonedaObjObjEquiv_obj_map a f

/-- The component of the cover at a morphism `f` is `f`. -/
@[reassoc (attr := simp)]
lemma ι_separatorCoverπ_app (X : C) (f : (shrinkCoyoneda.{w}.obj (op G)).obj X) :
    Sigma.ι (fun _ ↦ G) f ≫ (separatorCoverπ.{w} G).app X = shrinkCoyonedaObjObjEquiv f :=
  Sigma.ι_comp_desc _ _

variable {G}

/-- The canonical cover by a separator is an epimorphism. -/
lemma IsSeparator.epi_separatorCoverπ_app (hG : IsSeparator G) (X : C) :
    Epi ((separatorCoverπ.{w} G).app X) where
  left_cancellation u v h := by
    refine (isSeparator_def G).1 hG _ _ fun f ↦ ?_
    have hf := ι_separatorCoverπ_app G X (shrinkCoyonedaObjObjEquiv.{w}.symm f)
    rw [Equiv.apply_symm_apply] at hf
    exact hf ▸ (Category.assoc _ _ _).trans ((_ ≫= h).trans (Category.assoc _ _ _).symm)

end CategoryTheory
