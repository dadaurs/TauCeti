/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Monoidal.CommSq
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Monoidal
public import TauCeti.CategoryTheory.Sites.Descent.Square.CategoricalPullback

/-!
# Tensor products and duals of gluing triples along a square

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a monoidal pseudofunctor: its values are monoidal
categories, its pullback functors are strong monoidal and its composition isomorphisms are monoidal
(`Pseudofunctor.IsMonoidal`). Consider a commutative square
```
E --b--> Z
|        |
a        j
v        v
X --f--> Y
```
in `C`. Triples of an object `M` of `F` over `X`, an object `N` over `Z` and an isomorphism
`a^* M ≅ b^* N` over `E` are the objects of the categorical pullback of `a^*` and `b^*`, and they
have componentwise tensor products by
`TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Monoidal`: the tensor product of
`(M, N, φ)` and `(M', N', φ')` is `(M ⊗ M', N ⊗ N', φ ⊗ φ')`, with `φ ⊗ φ'` transported by the
tensor comparisons of `a^*` and `b^*`. This file shows that the constructions of
`TauCeti.CategoryTheory.Sites.Descent.Square.CategoricalPullback` are compatible with tensor
products and duals.

* The functor `F.toCategoricalPullback w`, which sends an object `Q` over `Y` to its triple
  `(f^* Q, j^* Q, a^* f^* Q ≅ b^* j^* Q)`, is strong monoidal, and so is the pullback
  `F.pullCategoricalPullback hX hZ` of triples along a morphism of spans. The components of their
  unit and tensor comparisons are those of the pullback functors of `F`. If the pullback functors of
  `F` are braided, both functors are braided.
* The isomorphism `F.toCategoricalPullbackCompPullIso`, by which triples commute with pullback along
  a morphism of squares, is monoidal.
* If the components `M` and `N` of a triple have right duals, then `(Mᘁ, Nᘁ)` is the pair of
  components of a right dual of the triple. The triple of a dual is the dual of the triple, by
  `(F.toCategoricalPullback w).mapRightDualIso Q`, and the pullback of a dual triple is the dual of
  the pullback, by `(F.pullCategoricalPullback hX hZ).mapRightDualIso x`. The components of these
  isomorphisms are the comparisons `f^*(Qᘁ) ≅ (f^* Q)ᘁ` for the pullback functors of `F`. By
  `CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom` they are compatible with the monoidal
  isomorphism `F.toCategoricalPullbackCompPullIso`.

The analogous statements for descent data along a family are in
`TauCeti.CategoryTheory.Sites.Descent.Monoidal`.

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*, for
  descent data.
-/

public section

open CategoryTheory MonoidalCategory Limits Opposite CategoricalPullback Functor.LaxMonoidal
  Functor.OplaxMonoidal
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

noncomputable section

variable {C : Type*} [Category* C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat)
  [∀ X, MonoidalCategory (F.obj X)] {X Y Z E : C} {f : X ⟶ Y} {j : Z ⟶ Y} {a : E ⟶ X} {b : E ⟶ Z}

section Monoidal

variable [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]

/-! ### The triple of an object -/

section ToCategoricalPullback

variable (w : a ≫ f = b ≫ j)

/-- The functor from objects over `Y` to triples is strong monoidal: the triple of a tensor product
is the tensor product of the triples. -/
instance monoidalToCategoricalPullback : (F.toCategoricalPullback w).Monoidal :=
  liftMonoidal (F := (F.map a.op.toLoc).toFunctor) (G := (F.map b.op.toLoc).toFunctor)
    (F.map f.op.toLoc).toFunctor (F.map j.op.toLoc).toFunctor
    (Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk w).op.toLoc.flip))

/-- The component over `X` of the unit comparison of the functor to triples is that of
`f^*`. -/
@[simp]
lemma ε_toCategoricalPullback_fst :
    (ε (F.toCategoricalPullback w)).fst = ε (F.map f.op.toLoc).toFunctor :=
  liftMonoidal_ε_fst ..

/-- The component over `Z` of the unit comparison of the functor to triples is that of
`j^*`. -/
@[simp]
lemma ε_toCategoricalPullback_snd :
    (ε (F.toCategoricalPullback w)).snd = ε (F.map j.op.toLoc).toFunctor :=
  liftMonoidal_ε_snd ..

/-- The component over `X` of the inverse unit comparison of the functor to triples is that of
`f^*`. -/
@[simp]
lemma η_toCategoricalPullback_fst :
    (η (F.toCategoricalPullback w)).fst = η (F.map f.op.toLoc).toFunctor :=
  liftMonoidal_η_fst ..

/-- The component over `Z` of the inverse unit comparison of the functor to triples is that of
`j^*`. -/
@[simp]
lemma η_toCategoricalPullback_snd :
    (η (F.toCategoricalPullback w)).snd = η (F.map j.op.toLoc).toFunctor :=
  liftMonoidal_η_snd ..

/-- The component over `X` of the tensor comparison of the functor to triples is that of
`f^*`. -/
@[simp]
lemma μ_toCategoricalPullback_fst (M N : F.obj (.mk (op Y))) :
    (μ (F.toCategoricalPullback w) M N).fst = μ (F.map f.op.toLoc).toFunctor M N :=
  liftMonoidal_μ_fst ..

/-- The component over `Z` of the tensor comparison of the functor to triples is that of
`j^*`. -/
@[simp]
lemma μ_toCategoricalPullback_snd (M N : F.obj (.mk (op Y))) :
    (μ (F.toCategoricalPullback w) M N).snd = μ (F.map j.op.toLoc).toFunctor M N :=
  liftMonoidal_μ_snd ..

/-- The component over `X` of the inverse tensor comparison of the functor to triples is that of
`f^*`. -/
@[simp]
lemma δ_toCategoricalPullback_fst (M N : F.obj (.mk (op Y))) :
    (δ (F.toCategoricalPullback w) M N).fst = δ (F.map f.op.toLoc).toFunctor M N :=
  liftMonoidal_δ_fst ..

/-- The component over `Z` of the inverse tensor comparison of the functor to triples is that of
`j^*`. -/
@[simp]
lemma δ_toCategoricalPullback_snd (M N : F.obj (.mk (op Y))) :
    (δ (F.toCategoricalPullback w) M N).snd = δ (F.map j.op.toLoc).toFunctor M N :=
  liftMonoidal_δ_snd ..

end ToCategoricalPullback

/-! ### Pullback of triples -/

section Pull

variable {X' Z' E' : C} {a' : E' ⟶ X'} {b' : E' ⟶ Z'} {uX : X' ⟶ X} {uZ : Z' ⟶ Z} {uE : E' ⟶ E}
  (hX : a' ≫ uX = uE ≫ a) (hZ : b' ≫ uZ = uE ≫ b)

/-- The isomorphisms of the pullbacks of triples, as a natural isomorphism between the two
composites from triples over `X ← E → Z` to objects over `E'`. -/
@[expose, simps!]
def pullCategoricalPullbackIso :
    (π₁ (F.map a.op.toLoc).toFunctor (F.map b.op.toLoc).toFunctor ⋙
        (F.map uX.op.toLoc).toFunctor) ⋙ (F.map a'.op.toLoc).toFunctor ≅
      (π₂ (F.map a.op.toLoc).toFunctor (F.map b.op.toLoc).toFunctor ⋙
        (F.map uZ.op.toLoc).toFunctor) ⋙ (F.map b'.op.toLoc).toFunctor :=
  NatIso.ofComponents (fun x ↦ ((F.pullCategoricalPullback hX hZ).obj x).iso)
    fun φ ↦ ((F.pullCategoricalPullback hX hZ).map φ).w

/-- The isomorphisms of the pullbacks of triples form a monoidal natural transformation. -/
instance isMonoidal_pullCategoricalPullbackIso_hom :
    NatTrans.IsMonoidal (F.pullCategoricalPullbackIso hX hZ).hom := by
  let A := (F.map a.op.toLoc).toFunctor
  let B := (F.map b.op.toLoc).toFunctor
  let V := (F.map uE.op.toLoc).toFunctor
  let e₁ : (F.map uX.op.toLoc).toFunctor ⋙ (F.map a'.op.toLoc).toFunctor ≅ A ⋙ V :=
    Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk hX).op.toLoc.flip)
  let e₂ : (F.map uZ.op.toLoc).toFunctor ⋙ (F.map b'.op.toLoc).toFunctor ≅ B ⋙ V :=
    Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk hZ).op.toLoc.flip)
  have : NatTrans.IsMonoidal e₁.hom :=
    F.isMonoidal_toNatIso_isoMapOfCommSq_hom (CommSq.mk hX).op.toLoc.flip
  have : NatTrans.IsMonoidal e₂.hom :=
    F.isMonoidal_toNatIso_isoMapOfCommSq_hom (CommSq.mk hZ).op.toLoc.flip
  -- The transformation is a composite of monoidal ones: the isomorphism of the triple `x` is
  -- pulled back to `E'` and composed with the base change isomorphisms `e₁` and `e₂`.
  convert (inferInstance : NatTrans.IsMonoidal ((Functor.associator (π₁ A B) _ _).hom ≫
    Functor.whiskerLeft (π₁ A B) e₁.hom ≫ (Functor.associator (π₁ A B) _ _).inv ≫
      Functor.whiskerRight (CatCommSq.iso (π₁ A B) (π₂ A B) A B).hom V ≫
        (Functor.associator (π₂ A B) _ _).hom ≫ Functor.whiskerLeft (π₂ A B) e₂.inv ≫
          (Functor.associator (π₂ A B) _ _).inv)) using 1
  ext x
  simp only [A, B, V, e₁, e₂, pullCategoricalPullbackIso_hom_app, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, catCommSq_iso_hom_app, Functor.comp_obj, Cat.Hom.toNatIso_hom,
    Cat.Hom.toNatIso_inv, Category.comp_id, Category.id_comp]
  -- What is left of the projections are the objects `x.fst` and `x.snd`.
  rfl

/-- The pullback of triples along a morphism of spans is strong monoidal. -/
instance monoidalPullCategoricalPullback : (F.pullCategoricalPullback hX hZ).Monoidal :=
  liftMonoidal (π₁ _ _ ⋙ (F.map uX.op.toLoc).toFunctor) (π₂ _ _ ⋙ (F.map uZ.op.toLoc).toFunctor)
    (F.pullCategoricalPullbackIso hX hZ)

/-- The component over `X'` of the unit comparison of the pullback of triples is that
of `uX^*`. -/
@[simp]
lemma ε_pullCategoricalPullback_fst :
    (ε (F.pullCategoricalPullback hX hZ)).fst = ε (F.map uX.op.toLoc).toFunctor :=
  (liftMonoidal_ε_fst ..).trans (π₁_comp_ε _)

/-- The component over `Z'` of the unit comparison of the pullback of triples is that
of `uZ^*`. -/
@[simp]
lemma ε_pullCategoricalPullback_snd :
    (ε (F.pullCategoricalPullback hX hZ)).snd = ε (F.map uZ.op.toLoc).toFunctor :=
  (liftMonoidal_ε_snd ..).trans (π₂_comp_ε _)

/-- The component over `X'` of the inverse unit comparison of the pullback of triples is that
of `uX^*`. -/
@[simp]
lemma η_pullCategoricalPullback_fst :
    (η (F.pullCategoricalPullback hX hZ)).fst = η (F.map uX.op.toLoc).toFunctor :=
  (liftMonoidal_η_fst ..).trans (π₁_comp_η _)

/-- The component over `Z'` of the inverse unit comparison of the pullback of triples is that
of `uZ^*`. -/
@[simp]
lemma η_pullCategoricalPullback_snd :
    (η (F.pullCategoricalPullback hX hZ)).snd = η (F.map uZ.op.toLoc).toFunctor :=
  (liftMonoidal_η_snd ..).trans (π₂_comp_η _)

/-- The component over `X'` of the tensor comparison of the pullback of triples is that
of `uX^*`. -/
@[simp]
lemma μ_pullCategoricalPullback_fst
    (x y : (F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor) :
    (μ (F.pullCategoricalPullback hX hZ) x y).fst = μ (F.map uX.op.toLoc).toFunctor x.fst y.fst :=
  (liftMonoidal_μ_fst ..).trans (π₁_comp_μ _ _ _)

/-- The component over `Z'` of the tensor comparison of the pullback of triples is that
of `uZ^*`. -/
@[simp]
lemma μ_pullCategoricalPullback_snd
    (x y : (F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor) :
    (μ (F.pullCategoricalPullback hX hZ) x y).snd = μ (F.map uZ.op.toLoc).toFunctor x.snd y.snd :=
  (liftMonoidal_μ_snd ..).trans (π₂_comp_μ _ _ _)

/-- The component over `X'` of the inverse tensor comparison of the pullback of triples is that
of `uX^*`. -/
@[simp]
lemma δ_pullCategoricalPullback_fst
    (x y : (F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor) :
    (δ (F.pullCategoricalPullback hX hZ) x y).fst = δ (F.map uX.op.toLoc).toFunctor x.fst y.fst :=
  (liftMonoidal_δ_fst ..).trans (π₁_comp_δ _ _ _)

/-- The component over `Z'` of the inverse tensor comparison of the pullback of triples is that
of `uZ^*`. -/
@[simp]
lemma δ_pullCategoricalPullback_snd
    (x y : (F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor) :
    (δ (F.pullCategoricalPullback hX hZ) x y).snd = δ (F.map uZ.op.toLoc).toFunctor x.snd y.snd :=
  (liftMonoidal_δ_snd ..).trans (π₂_comp_δ _ _ _)

variable {Y' : C} {f' : X' ⟶ Y'} {j' : Z' ⟶ Y'} {uY : Y' ⟶ Y}

/-- The isomorphism by which triples commute with pullback along a morphism of squares is
monoidal. -/
instance isMonoidal_toCategoricalPullbackCompPullIso_hom (w : a ≫ f = b ≫ j)
    (w' : a' ≫ f' = b' ≫ j') (hf : uX ≫ f = f' ≫ uY) (hj : uZ ≫ j = j' ≫ uY) :
    NatTrans.IsMonoidal (F.toCategoricalPullbackCompPullIso w w' hX hZ hf hj).hom where
  -- In each component the equation is the one for the base change isomorphism over `X'` or `Z'`,
  -- because the components of the triple of an object are its pullbacks by definition.
  unit := by
    apply CategoricalPullback.hom_ext
    · simp only [comp_fst, comp_ε, Category.assoc, tensorUnit_fst, ε_pullCategoricalPullback_fst,
        pullCategoricalPullback_map_fst, ε_toCategoricalPullback_fst, toCategoricalPullback_map_fst,
        toCategoricalPullbackCompPullIso_hom_app_fst]
      exact F.ε_comp_map_ε_comp_isoMapOfCommSq_inv_app (CommSq.mk hf).op.toLoc
    · simp only [comp_snd, comp_ε, Category.assoc, tensorUnit_snd, ε_pullCategoricalPullback_snd,
        pullCategoricalPullback_map_snd, ε_toCategoricalPullback_snd, toCategoricalPullback_map_snd,
        toCategoricalPullbackCompPullIso_hom_app_snd]
      exact F.ε_comp_map_ε_comp_isoMapOfCommSq_inv_app (CommSq.mk hj).op.toLoc
  tensor M N := by
    apply CategoricalPullback.hom_ext
    · simp only [comp_fst, comp_μ, Category.assoc, tensorObj_fst, μ_pullCategoricalPullback_fst,
        pullCategoricalPullback_map_fst, μ_toCategoricalPullback_fst, toCategoricalPullback_map_fst,
        toCategoricalPullbackCompPullIso_hom_app_fst, tensorHom_fst]
      exact F.μ_comp_map_μ_comp_isoMapOfCommSq_inv_app (CommSq.mk hf).op.toLoc M N
    · simp only [comp_snd, comp_μ, Category.assoc, tensorObj_snd, μ_pullCategoricalPullback_snd,
        pullCategoricalPullback_map_snd, μ_toCategoricalPullback_snd, toCategoricalPullback_map_snd,
        toCategoricalPullbackCompPullIso_hom_app_snd, tensorHom_snd]
      exact F.μ_comp_map_μ_comp_isoMapOfCommSq_inv_app (CommSq.mk hj).op.toLoc M N

end Pull

/-! ### Duals -/

section RightDual

section ToCategoricalPullback

variable (w : a ≫ f = b ≫ j) (Q : F.obj (.mk (op Y)))
  [hf : HasRightDual ((F.map f.op.toLoc).toFunctor.obj Q)]
  [hj : HasRightDual ((F.map j.op.toLoc).toFunctor.obj Q)]

/-- The first component of the triple of `Q` is `f^* Q`, so it has a right dual if `f^* Q` does. -/
instance hasRightDualToCategoricalPullbackObjFst :
    HasRightDual ((F.toCategoricalPullback w).obj Q).fst := hf

/-- The second component of the triple of `Q` is `j^* Q`, so it has a right dual if `j^* Q` does. -/
instance hasRightDualToCategoricalPullbackObjSnd :
    HasRightDual ((F.toCategoricalPullback w).obj Q).snd := hj

variable [HasRightDual Q]

/-- The comparison of the triple of `Qᘁ` with the dual of the triple of `Q` has over `X` the
component `f^*(Qᘁ) ⟶ (f^* Q)ᘁ`. -/
@[simp]
lemma mapRightDualIso_toCategoricalPullback_hom_fst :
    ((F.toCategoricalPullback w).mapRightDualIso Q).hom.fst =
      ((F.map f.op.toLoc).toFunctor.mapRightDualIso Q).hom :=
  congrArg Iso.hom (liftMonoidal_mapRightDualIso_fst _ _ _ Q)

/-- The comparison of the triple of `Qᘁ` with the dual of the triple of `Q` has over `Z` the
component `j^*(Qᘁ) ⟶ (j^* Q)ᘁ`. -/
@[simp]
lemma mapRightDualIso_toCategoricalPullback_hom_snd :
    ((F.toCategoricalPullback w).mapRightDualIso Q).hom.snd =
      ((F.map j.op.toLoc).toFunctor.mapRightDualIso Q).hom :=
  congrArg Iso.hom (liftMonoidal_mapRightDualIso_snd _ _ _ Q)

end ToCategoricalPullback

section Pull

variable {X' Z' E' : C} {a' : E' ⟶ X'} {b' : E' ⟶ Z'} {uX : X' ⟶ X} {uZ : Z' ⟶ Z} {uE : E' ⟶ E}
  (hX : a' ≫ uX = uE ≫ a) (hZ : b' ≫ uZ = uE ≫ b)
  (x : (F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor)
  [h₁ : HasRightDual ((F.map uX.op.toLoc).toFunctor.obj x.fst)]
  [h₂ : HasRightDual ((F.map uZ.op.toLoc).toFunctor.obj x.snd)]

/-- The first component of the pullback of a triple `x` is `uX^* x.fst`, so it has a right dual if
`uX^* x.fst` does. -/
instance hasRightDualPullCategoricalPullbackObjFst :
    HasRightDual ((F.pullCategoricalPullback hX hZ).obj x).fst := h₁

/-- The second component of the pullback of a triple `x` is `uZ^* x.snd`, so it has a right dual if
`uZ^* x.snd` does. -/
instance hasRightDualPullCategoricalPullbackObjSnd :
    HasRightDual ((F.pullCategoricalPullback hX hZ).obj x).snd := h₂

variable [HasRightDual x.fst] [HasRightDual x.snd]

/-- The comparison of the pullback of the dual of a triple `x` with the dual of its pullback has
over `X'` the component `uX^*(x.fstᘁ) ⟶ (uX^* x.fst)ᘁ`. -/
@[simp]
lemma mapRightDualIso_pullCategoricalPullback_hom_fst :
    ((F.pullCategoricalPullback hX hZ).mapRightDualIso x).hom.fst =
      ((F.map uX.op.toLoc).toFunctor.mapRightDualIso x.fst).hom := by
  refine ExactPairing.rightHom_ext (X := (F.map uX.op.toLoc).toFunctor.obj x.fst)
    (Y := ((F.map uX.op.toLoc).toFunctor.obj x.fst)ᘁ) ?_
  refine Eq.trans ?_ (Functor.mapRightDualIso_hom_whiskerRight_evaluation x.fst).symm
  -- The components of the pullback of `x` are the pullbacks of those of `x` by definition.
  exact (congrArg Hom.fst
      ((F.pullCategoricalPullback hX hZ).mapRightDualIso_hom_whiskerRight_evaluation x)).trans
    (congrArg₂ (fun u v ↦ u ≫ _ ≫ v) (F.μ_pullCategoricalPullback_fst hX hZ _ _)
      (F.η_pullCategoricalPullback_fst hX hZ))

/-- The comparison of the pullback of the dual of a triple `x` with the dual of its pullback has
over `Z'` the component `uZ^*(x.sndᘁ) ⟶ (uZ^* x.snd)ᘁ`. -/
@[simp]
lemma mapRightDualIso_pullCategoricalPullback_hom_snd :
    ((F.pullCategoricalPullback hX hZ).mapRightDualIso x).hom.snd =
      ((F.map uZ.op.toLoc).toFunctor.mapRightDualIso x.snd).hom := by
  refine ExactPairing.rightHom_ext (X := (F.map uZ.op.toLoc).toFunctor.obj x.snd)
    (Y := ((F.map uZ.op.toLoc).toFunctor.obj x.snd)ᘁ) ?_
  refine Eq.trans ?_ (Functor.mapRightDualIso_hom_whiskerRight_evaluation x.snd).symm
  -- The components of the pullback of `x` are the pullbacks of those of `x` by definition.
  exact (congrArg Hom.snd
      ((F.pullCategoricalPullback hX hZ).mapRightDualIso_hom_whiskerRight_evaluation x)).trans
    (congrArg₂ (fun u v ↦ u ≫ _ ≫ v) (F.μ_pullCategoricalPullback_snd hX hZ _ _)
      (F.η_pullCategoricalPullback_snd hX hZ))

end Pull

end RightDual

end Monoidal

/-! ### Braidings -/

section Braided

variable [∀ X, BraidedCategory (F.obj X)] [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Braided]
  [F.IsMonoidal]

/-- The functor from objects over `Y` to triples is braided if the pullback functors of `F` are. -/
instance braidedToCategoricalPullback (w : a ≫ f = b ≫ j) : (F.toCategoricalPullback w).Braided :=
  liftBraided (F.map a.op.toLoc).toFunctor (F.map b.op.toLoc).toFunctor
    (F.map f.op.toLoc).toFunctor (F.map j.op.toLoc).toFunctor
    (Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk w).op.toLoc.flip))

/-- The pullback of triples along a morphism of spans is braided if the pullback functors of `F`
are. -/
instance braidedPullCategoricalPullback {X' Z' E' : C} {a' : E' ⟶ X'} {b' : E' ⟶ Z'}
    {uX : X' ⟶ X} {uZ : Z' ⟶ Z} {uE : E' ⟶ E} (hX : a' ≫ uX = uE ≫ a) (hZ : b' ≫ uZ = uE ≫ b) :
    (F.pullCategoricalPullback hX hZ).Braided :=
  liftBraided _ _ (π₁ _ _ ⋙ (F.map uX.op.toLoc).toFunctor)
    (π₂ _ _ ⋙ (F.map uZ.op.toLoc).toFunctor)
    (F.pullCategoricalPullbackIso hX hZ)

end Braided

end

end CategoryTheory.Pseudofunctor
