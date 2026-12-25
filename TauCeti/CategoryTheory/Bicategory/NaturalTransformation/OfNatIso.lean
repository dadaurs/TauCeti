/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

/-!
# Strong transformations into a restricted pseudofunctor from natural isomorphisms

Let `F : LocallyDiscrete K ⥤ᵖ Cat` and `G : LocallyDiscrete L ⥤ᵖ Cat` be pseudofunctors, and let `P`
be a pseudofunctor from `LocallyDiscrete K` to `LocallyDiscrete L`, for instance one defined by a
functor. This file constructs a strong transformation `F ⟶ P.comp G` from functors
`a X : F(X) ⥤ G(P(X))` and natural isomorphisms `F(u) ⋙ a Y ≅ a X ⋙ G(P(u))` which satisfy the unit
and composition conditions on objects.

The conditions are stated in terms of the comparison isomorphisms of `G`, not of `P.comp G`. The
natural transformations underlying the comparison isomorphisms of `F` and `G` enter as variables `s`
and `t` with a defining equation. In applications the values of `P` are often equal to the expected
objects only by unfolding, and then the comparison isomorphisms can be matched as a whole, without
an evaluation at an object.

## Main definitions

* `CategoryTheory.Pseudofunctor.StrongTrans.ofNatIso`: the strong transformation.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055), Definition 4.2.1.
-/

public section

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

private theorem naturality_comp_of_app {D₀ D₁ D₂ E₀ E₁ E₂ : Cat.{v, u}} {T₀₁ : D₀ ⟶ D₁}
    {T₁₂ : D₁ ⟶ D₂} {T₀₂ : D₀ ⟶ D₂} {U₀₁ : E₀ ⟶ E₁} {U₁₂ : E₁ ⟶ E₂} {U₀₂ : E₀ ⟶ E₂}
    {a₀ : D₀ ⟶ E₀} {a₁ : D₁ ⟶ E₁} {a₂ : D₂ ⟶ E₂} (n₀₁ : T₀₁ ≫ a₁ ≅ a₀ ≫ U₀₁)
    (n₁₂ : T₁₂ ≫ a₂ ≅ a₁ ≫ U₁₂) (n₀₂ : T₀₂ ≫ a₂ ≅ a₀ ≫ U₀₂) (mT : T₀₂ ≅ T₀₁ ≫ T₁₂)
    (mU : U₀₂ ≅ U₀₁ ≫ U₁₂)
    (h : ∀ X, n₀₂.hom.toNatTrans.app X ≫ mU.hom.toNatTrans.app (a₀.toFunctor.obj X) =
      a₂.toFunctor.map (mT.hom.toNatTrans.app X) ≫
        n₁₂.hom.toNatTrans.app (T₀₁.toFunctor.obj X) ≫
          U₁₂.toFunctor.map (n₀₁.hom.toNatTrans.app X)) :
    n₀₂.hom ≫ a₀ ◁ mU.hom = mT.hom ▷ a₂ ≫ (α_ _ _ _).hom ≫ T₀₁ ◁ n₁₂.hom ≫
      (α_ _ _ _).inv ≫ n₀₁.hom ▷ U₁₂ ≫ (α_ _ _ _).hom := by
  ext X
  simpa using h X

private theorem eq_comp_id_id {K : Type*} [Category* K] {a b : K} (f : a ⟶ b) :
    f = f ≫ 𝟙 _ ≫ 𝟙 _ := by simp

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
  (F : LocallyDiscrete K ⥤ᵖ Cat.{v, u}) (P : LocallyDiscrete K ⥤ᵖ LocallyDiscrete L)
  (G : LocallyDiscrete L ⥤ᵖ Cat.{v, u}) (a : ∀ X, F.obj X ⥤ G.obj (P.obj X))
  (n : ∀ {X Y : LocallyDiscrete K} (u : X ⟶ Y),
    (F.map u).toFunctor ⋙ a Y ≅ a X ⋙ (G.map (P.map u)).toFunctor)
  (map_id : ∀ (X : LocallyDiscrete K)
    {s : (F.map (𝟙 X)).toFunctor ⟶ Cat.Hom.toFunctor (𝟙 (F.obj X))}
    (_ : s = (F.mapId X).hom.toNatTrans)
    {t : (G.map (P.map (𝟙 X))).toFunctor ⟶ Cat.Hom.toFunctor (𝟙 (G.obj (P.obj X)))}
    (_ : t = (G.mapId' (P.map (𝟙 X))
      (LocallyDiscrete.eq_of_hom (P.mapId X).hom)).hom.toNatTrans) (M : F.obj X),
    (n (𝟙 X)).hom.app M ≫ t.app ((a X).obj M) = (a X).map (s.app M))
  (map_comp : ∀ {X Y Z : LocallyDiscrete K} (f : X ⟶ Y) (g : Y ⟶ Z)
    {s : (F.map (f ≫ g)).toFunctor ⟶ (F.map f ≫ F.map g).toFunctor}
    (_ : s = (F.mapComp f g).hom.toNatTrans)
    {t : (G.map (P.map (f ≫ g))).toFunctor ⟶ (G.map (P.map f) ≫ G.map (P.map g)).toFunctor}
    (_ : t = (G.mapComp' (P.map f) (P.map g) (P.map (f ≫ g))
      (LocallyDiscrete.eq_of_hom (P.mapComp f g).hom).symm).hom.toNatTrans) (M : F.obj X),
    (n (f ≫ g)).hom.app M ≫ t.app ((a X).obj M) =
      (a Z).map (s.app M) ≫ (n g).hom.app ((F.map f).toFunctor.obj M) ≫
        (G.map (P.map g)).toFunctor.map ((n f).hom.app M))

/-- The strong transformation `F ⟶ P.comp G` with components the functors `a X`, defined by natural
isomorphisms `F(u) ⋙ a Y ≅ a X ⋙ G(P(u))` which are compatible with the unit and composition
isomorphisms. -/
-- The body is exposed so that the naturality isomorphisms can be stated in terms of the components,
-- as in `ofNatIso_naturality`.
@[expose]
def ofNatIso : F ⟶ P.comp G where
  app X := (a X).toCatHom
  naturality u := Cat.Hom.isoMk (n u)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete F
    (P.comp G) (fun X ↦ (a X).toCatHom) (fun u ↦ Cat.Hom.isoMk (n u)) η
  naturality_id X := by
    rw [Pseudofunctor.comp_mapId_eq_mapId']
    ext M
    exact (map_id X rfl rfl M).trans (eq_comp_id_id _)
  naturality_comp f g := by
    rw [Pseudofunctor.comp_mapComp_eq_mapComp']
    exact naturality_comp_of_app _ _ _ _ _ fun M ↦ map_comp f g rfl rfl M

@[simp]
theorem ofNatIso_app (X : LocallyDiscrete K) :
    (ofNatIso F P G a n map_id map_comp).app X = (a X).toCatHom := (rfl)

@[simp]
theorem ofNatIso_naturality {X Y : LocallyDiscrete K} (u : X ⟶ Y) :
    (ofNatIso F P G a n map_id map_comp).naturality u = Cat.Hom.isoMk (n u) := (rfl)

end CategoryTheory.Pseudofunctor.StrongTrans
