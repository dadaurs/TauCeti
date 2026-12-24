/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Square.Basic
import TauCeti.CategoryTheory.Functor.Basic

/-!
# The category of gluing triples along a square

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and consider a commutative square
```
E --b--> Z
|        |
a        j
v        v
X --f--> Y
```
in `C`. A *triple* consists of an object `M` of `F` over `X`, an object `N` over `Z` and an
isomorphism `a^* M ≅ b^* N` over `E`. Triples are the objects of the categorical pullback
`(F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor`
(`CategoryTheory.Limits.CategoricalPullback`), and every object `Q` over `Y` has an underlying
triple `(f^* Q, j^* Q, a^* f^* Q ≅ b^* j^* Q)`.

Suppose that the square is cartesian, that `j` is a monomorphism, that `F` is a prestack and that
`X ×_Y X` is covered by the arrows which equalise the two projections or lie over `Z`. Then the
category of descent data for the pair `{f, j}` is equivalent to the category of triples, and so
`F` has effective descent for `{f, j}` if and only if the functor from objects over `Y` to triples
is an equivalence. This upgrades to categories the statements about single descent data and
triples of `TauCeti.CategoryTheory.Sites.Descent.Square.Basic`.

## Main definitions

* `CategoryTheory.Pseudofunctor.toCategoricalPullback`: the functor from objects over `Y` to
  triples.
* `CategoryTheory.Pseudofunctor.DescentData.toCategoricalPullback`: the functor from descent data
  for `{f, j}` to triples.
* `CategoryTheory.Pseudofunctor.DescentData.toDescentDataCompToCategoricalPullbackIso`: the triple
  of the descent datum of an object over `Y` is the triple of the object.
* `CategoryTheory.Pseudofunctor.pullCategoricalPullback`: the pullback of triples along a morphism
  of spans.
* `CategoryTheory.Pseudofunctor.toCategoricalPullbackCompPullIso`: the triple of an object over
  `Y` commutes with pullback along a morphism of squares.

## Main results

* `CategoryTheory.Pseudofunctor.DescentData.isEquivalence_toCategoricalPullback`: descent data for
  `{f, j}` are equivalent to triples.
* `CategoryTheory.Pseudofunctor.isStackFor_pairArrows_iff_isEquivalence_toCategoricalPullback`:
  effective descent for `{f, j}` in terms of triples.
-/

public section

open CategoryTheory Limits Opposite CategoricalPullback

universe u v u' v'

namespace CategoryTheory.Pseudofunctor

open WalkingPair

variable {C : Type u} [Category.{v} C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
  {X Y Z E : C} {f : X ⟶ Y} {j : Z ⟶ Y} {a : E ⟶ X} {b : E ⟶ Z}

/-- The functor which sends an object `Q` of `F` over `Y` to its triple along the commutative
square `a ≫ f = b ≫ j`: the two pullbacks `f^* Q` and `j^* Q`, and the canonical isomorphism
`a^* f^* Q ≅ b^* j^* Q`. -/
@[expose, simps!]
def toCategoricalPullback (w : a ≫ f = b ≫ j) :
    F.obj (.mk (op Y)) ⥤ (F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor :=
  (CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    { fst := (F.map f.op.toLoc).toFunctor
      snd := (F.map j.op.toLoc).toFunctor
      iso := Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk w).op.toLoc.flip) }

/-! ### Pullback of triples -/

section Pull

variable {X' Z' E' : C} {a' : E' ⟶ X'} {b' : E' ⟶ Z'} {uX : X' ⟶ X} {uZ : Z' ⟶ Z} {uE : E' ⟶ E}

/-- The pullback of triples along a morphism `(uX, uE, uZ)` from the span `X' ← E' → Z'` to the
span `X ← E → Z`. It sends `(M, N, φ)` to `(uX^* M, uZ^* N)` with the isomorphism
`a'^* uX^* M ≅ uE^* a^* M ≅ uE^* b^* N ≅ b'^* uZ^* N` given by `uE^* φ`. -/
@[expose, simps]
def pullCategoricalPullback (hX : a' ≫ uX = uE ≫ a) (hZ : b' ≫ uZ = uE ≫ b) :
    (F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor ⥤
      (F.map a'.op.toLoc).toFunctor ⊡ (F.map b'.op.toLoc).toFunctor where
  obj x :=
    { fst := (F.map uX.op.toLoc).toFunctor.obj x.fst
      snd := (F.map uZ.op.toLoc).toFunctor.obj x.snd
      iso := (Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk hX).op.toLoc.flip)).app x.fst ≪≫
        (F.map uE.op.toLoc).toFunctor.mapIso x.iso ≪≫
          (Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk hZ).op.toLoc.flip)).symm.app x.snd }
  map {x y} φ :=
    { fst := (F.map uX.op.toLoc).toFunctor.map φ.fst
      snd := (F.map uZ.op.toLoc).toFunctor.map φ.snd
      w := by
        have h₁ := (F.isoMapOfCommSq (CommSq.mk hX).op.toLoc.flip).hom.toNatTrans.naturality φ.fst
        have h₂ := (F.isoMapOfCommSq (CommSq.mk hZ).op.toLoc.flip).inv.toNatTrans.naturality φ.snd
        simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj] at h₁ h₂
        simp only [Iso.trans_hom, Iso.app_hom, Cat.Hom.toNatIso_hom, Functor.mapIso_hom,
          Iso.symm_hom, Cat.Hom.toNatIso_inv, Category.assoc]
        rw [reassoc_of% h₁, ← h₂, ← Functor.map_comp_assoc, φ.w, Functor.map_comp_assoc] }

open LocallyDiscreteOpToCat in
/-- The isomorphism of the pullback of a triple `(M, N, φ)`, expressed by the pullback of `φ` to a
morphism between the pullbacks of `M` and `N` along the composites `E' ⟶ X' ⟶ X` and
`E' ⟶ Z' ⟶ Z`. -/
lemma pullCategoricalPullback_obj_iso_hom_eq (hX : a' ≫ uX = uE ≫ a) (hZ : b' ≫ uZ = uE ≫ b)
    (x : (F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor) :
    ((F.pullCategoricalPullback hX hZ).obj x).iso.hom =
      (F.mapComp' uX.op.toLoc a'.op.toLoc (a' ≫ uX).op.toLoc).inv.toNatTrans.app x.fst ≫
        pullHom x.iso.hom uE (a' ≫ uX) (b' ≫ uZ) hX.symm hZ.symm ≫
          (F.mapComp' uZ.op.toLoc b'.op.toLoc (b' ≫ uZ).op.toLoc).hom.toNatTrans.app x.snd := by
  refine (congrArg₂ (· ≫ (F.map uE.op.toLoc).toFunctor.map x.iso.hom ≫ ·)
    (congrArg (·.hom.toNatTrans.app x.fst)
      (F.isoMapOfCommSq_eq (CommSq.mk hX).op.toLoc.flip (a' ≫ uX).op.toLoc rfl))
    (congrArg (·.inv.toNatTrans.app x.snd)
      (F.isoMapOfCommSq_eq (CommSq.mk hZ).op.toLoc.flip (b' ≫ uZ).op.toLoc rfl))).trans ?_
  simp [pullHom]

end Pull

/-! ### Descent data and triples -/

namespace DescentData

variable {F}

/-- The functor which sends a descent datum `D` for the pair `{f, j}` to its triple along the
commutative square `a ≫ f = b ≫ j`: the two objects of `D` and the transition of `D` over `E`. -/
@[expose, simps]
def toCategoricalPullback (w : a ≫ f = b ≫ j) :
    F.DescentData (pairArrows f j) ⥤
      (F.map a.op.toLoc).toFunctor ⊡ (F.map b.op.toLoc).toFunctor where
  obj D := ⟨D.obj left, D.obj right, D.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl w.symm⟩
  map φ := ⟨φ.hom left, φ.hom right, φ.comm (a ≫ f) (i₁ := left) (i₂ := right) a b rfl w.symm⟩

/-- The triple of the descent datum of an object `Q` over `Y` is the triple of `Q`. -/
def toDescentDataCompToCategoricalPullbackIso (w : a ≫ f = b ≫ j) :
    F.toDescentData (pairArrows f j) ⋙ toCategoricalPullback w ≅ F.toCategoricalPullback w :=
  NatIso.ofComponents (fun M ↦ CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
    (Functor.map_id_comp_eq_comp_map_id _ _ (congrArg (·.hom.toNatTrans.app M)
      (F.isoMapOfCommSq_eq (CommSq.mk w).op.toLoc.flip (a ≫ f).op.toLoc rfl))))
    fun _ ↦ CategoricalPullback.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The component over `X` of the comparison between the triple of the descent datum of `Q` and the
triple of `Q` is the identity of `f^* Q`. -/
@[simp]
lemma toDescentDataCompToCategoricalPullbackIso_hom_app_fst (w : a ≫ f = b ≫ j)
    (Q : F.obj (.mk (op Y))) :
    ((toDescentDataCompToCategoricalPullbackIso w).hom.app Q).fst =
      𝟙 ((F.toCategoricalPullback w).obj Q).fst :=
  (rfl)

/-- The component over `Z` of the comparison between the triple of the descent datum of `Q` and the
triple of `Q` is the identity of `j^* Q`. -/
@[simp]
lemma toDescentDataCompToCategoricalPullbackIso_hom_app_snd (w : a ≫ f = b ≫ j)
    (Q : F.obj (.mk (op Y))) :
    ((toDescentDataCompToCategoricalPullbackIso w).hom.app Q).snd =
      𝟙 ((F.toCategoricalPullback w).obj Q).snd :=
  (rfl)

section Equivalence

variable [Mono j] {P : C} {p₁ p₂ : P ⟶ X} {J : GrothendieckTopology C} [F.IsPrestack J]

/-- **Descent data along a square are triples.** Let `F` be a prestack, `j : Z ⟶ Y` a monomorphism
and `f : X ⟶ Y`, with `E = X ×_Y Z`, such that `X ×_Y X` is covered by the arrows which equalise
the two projections or lie over `Z`. Then the functor from descent data for `{f, j}` to triples is
an equivalence of categories. -/
theorem isEquivalence_toCategoricalPullback (H : IsPullback a b f j) (hP : IsPullback p₁ p₂ f f)
    (hR : Sieve.eqOrFactorsThru p₁ p₂ (p₁ ≫ f) j ∈ J P) :
    (toCategoricalPullback (F := F) H.w).IsEquivalence where
  faithful.map_injective h := hom_ext fun
    | left => congrArg CategoricalPullback.Hom.fst h
    | right => congrArg CategoricalPullback.Hom.snd h
  full.map_surjective φ :=
    ⟨⟨fun | left => φ.fst | right => φ.snd, comm_of_isPullback_of_square H hP hR _ φ.w⟩, rfl⟩
  essSurj.mem_essImage := by
    rintro ⟨M, N, φ⟩
    -- The objects of `ofSquare` are `M` and `N` only up to propositional equality. For a variable
    -- descent datum these equalities can be substituted, and its triple is then `(M, N, φ)`.
    have key (D : F.DescentData (pairArrows f j)) (hl : D.obj left = M) (hr : D.obj right = N)
        (h : D.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
          eqToIso (congrArg (F.map a.op.toLoc).toFunctor.obj hl) ≪≫ φ ≪≫
            eqToIso (congrArg (F.map b.op.toLoc).toFunctor.obj hr.symm)) :
        (toCategoricalPullback (F := F) H.w).essImage ⟨M, N, φ⟩ := by
      subst hl hr
      obtain rfl : D.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm = φ := by
        simpa using h
      exact ⟨D, ⟨Iso.refl _⟩⟩
    exact key _ (ofSquare_obj_left H hP hR M N φ) (ofSquare_obj_right H hP hR M N φ)
      (ofSquare_iso_left_right H hP hR M N φ _ rfl H.w.symm)

end Equivalence

end DescentData

open DescentData

/-- **Effective descent along a square, in terms of triples.** Let `F` be a prestack, `j : Z ⟶ Y` a
monomorphism and `f : X ⟶ Y`, with `E = X ×_Y Z`, such that `X ×_Y X` is covered by the arrows
which equalise the two projections or lie over `Z`. Then `F` has effective descent for `{f, j}` if
and only if the functor from objects over `Y` to triples, consisting of an object over `X`, an
object over `Z` and an isomorphism of their pullbacks to `E`, is an equivalence of categories. -/
theorem isStackFor_pairArrows_iff_isEquivalence_toCategoricalPullback [Mono j] {P : C}
    {p₁ p₂ : P ⟶ X} {J : GrothendieckTopology C} [F.IsPrestack J] (H : IsPullback a b f j)
    (hP : IsPullback p₁ p₂ f f) (hR : Sieve.eqOrFactorsThru p₁ p₂ (p₁ ≫ f) j ∈ J P) :
    F.IsStackFor (Presieve.ofArrows _ (pairArrows f j)) ↔
      (F.toCategoricalPullback H.w).IsEquivalence := by
  have := isEquivalence_toCategoricalPullback (F := F) H hP hR
  rw [isStackFor_ofArrows_iff,
    ← Functor.isEquivalence_iff_of_iso (toDescentDataCompToCategoricalPullbackIso H.w)]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ Functor.isEquivalence_of_comp_right _
    (DescentData.toCategoricalPullback H.w)⟩

/-! ### Compatibility with pullback -/

section BaseChange

variable {X' Y' Z' E' : C} {f' : X' ⟶ Y'} {j' : Z' ⟶ Y'} {a' : E' ⟶ X'} {b' : E' ⟶ Z'}
  {uX : X' ⟶ X} {uZ : Z' ⟶ Z} {uE : E' ⟶ E} {uY : Y' ⟶ Y}

/-- The morphism of families with components `uX` and `uZ`. -/
private abbrev pairMap (uX : X' ⟶ X) (uZ : Z' ⟶ Z) :
    ∀ i, pairFunction X' Z' i ⟶ pairFunction X Z i
  | left => uX
  | right => uZ

private lemma pairMap_comp (hf : uX ≫ f = f' ≫ uY) (hj : uZ ≫ j = j' ≫ uY) :
    ∀ i, pairMap uX uZ i ≫ pairArrows f j i = pairArrows f' j' i ≫ uY
  | left => hf
  | right => hj

variable {F} in
/-- The triple of the pullback of a descent datum is the pullback of its triple. -/
private def pullFunctorCompToCategoricalPullbackIso (w : a ≫ f = b ≫ j) (w' : a' ≫ f' = b' ≫ j')
    (hX : a' ≫ uX = uE ≫ a) (hZ : b' ≫ uZ = uE ≫ b) (hf : uX ≫ f = f' ≫ uY)
    (hj : uZ ≫ j = j' ≫ uY) :
    pullFunctor F (α := fun i ↦ i) (p' := pairMap uX uZ) (pairMap_comp hf hj) ⋙
        DescentData.toCategoricalPullback w' ≅
      DescentData.toCategoricalPullback w ⋙ F.pullCategoricalPullback hX hZ :=
  NatIso.ofComponents (fun D ↦ CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    refine Functor.map_id_comp_eq_comp_map_id _ _ (Eq.symm ?_)
    refine (pullFunctorObjHom_eq (α := fun i ↦ i) (p' := pairMap uX uZ) (pairMap_comp hf hj) D
      (a' ≫ f') (j₁ := left) (j₂ := right) a' b' (uE ≫ a ≫ f) (a' ≫ uX) (b' ≫ uZ) rfl w'.symm
      (by rw [Category.assoc, ← hf, reassoc_of% hX]) rfl rfl).trans ?_
    refine Eq.trans ?_ (F.pullCategoricalPullback_obj_iso_hom_eq hX hZ
      ((DescentData.toCategoricalPullback w).obj D)).symm
    exact congrArg (fun g ↦ _ ≫ g ≫ _) (D.pullHom_hom uE (a ≫ f) (uE ≫ a ≫ f) rfl (i₁ := left)
      (i₂ := right) a b rfl w.symm (a' ≫ uX) (b' ≫ uZ) hX.symm hZ.symm).symm))
    fun _ ↦ CategoricalPullback.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Triples commute with pullback.** For a morphism `(uX, uE, uZ, uY)` between two commutative
squares, the pullback along `(uX, uE, uZ)` of the triple of an object `Q` over `Y` is the triple of
the pullback `uY^* Q`. The components are the canonical isomorphisms `uX^* f^* Q ≅ f'^* uY^* Q` and
`uZ^* j^* Q ≅ j'^* uY^* Q`. -/
def toCategoricalPullbackCompPullIso (w : a ≫ f = b ≫ j) (w' : a' ≫ f' = b' ≫ j')
    (hX : a' ≫ uX = uE ≫ a) (hZ : b' ≫ uZ = uE ≫ b) (hf : uX ≫ f = f' ≫ uY)
    (hj : uZ ≫ j = j' ≫ uY) :
    F.toCategoricalPullback w ⋙ F.pullCategoricalPullback hX hZ ≅
      (F.map uY.op.toLoc).toFunctor ⋙ F.toCategoricalPullback w' :=
  Functor.isoWhiskerRight (toDescentDataCompToCategoricalPullbackIso w).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (pullFunctorCompToCategoricalPullbackIso w w' hX hZ hf hj).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (toDescentDataCompPullFunctorIso F (α := fun i ↦ i)
      (p' := pairMap uX uZ) (pairMap_comp hf hj)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (toDescentDataCompToCategoricalPullbackIso w')

/-- The composite of a morphism `k` with the identities contributed by the other factors of
`toCategoricalPullbackCompPullIso`.

The two lemmas below apply this statement up to definitional equality: over `X'` or `Z'`, the
components of the seven factors of `toCategoricalPullbackCompPullIso` unfold, in this order, to
* `G.map (𝟙 x)`, with `G` the pullback along `uX` or `uZ`, for the whiskered inverse of
  `toDescentDataCompToCategoricalPullbackIso w`;
* `𝟙 _`, for an associator;
* `𝟙 _`, for the inverse of `pullFunctorCompToCategoricalPullbackIso`;
* `𝟙 _`, for the inverse of an associator;
* `k`, for `toDescentDataCompPullFunctorIso`, the only factor which is not an identity;
* `𝟙 _`, for an associator;
* `𝟙 _`, for `toDescentDataCompToCategoricalPullbackIso w'`.

Rewriting the composite with `simp` does not work: the sources and targets of these identities agree
only after unfolding `toCategoricalPullback` and `toDescentData`, so that `Functor.map_id` and
`Category.id_comp` do not apply to it as it stands. -/
private lemma map_id_comp_comp_id {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B) {x : A}
    {y : B} (k : G.obj x ⟶ y) :
    G.map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ k ≫ 𝟙 _ ≫ 𝟙 _ = k := by
  simp

/-- The component over `X'` of the comparison between the pullback of a triple and the triple of a
pullback is the canonical isomorphism `uX^* f^* Q ≅ f'^* uY^* Q`. -/
@[simp]
lemma toCategoricalPullbackCompPullIso_hom_app_fst (w : a ≫ f = b ≫ j) (w' : a' ≫ f' = b' ≫ j')
    (hX : a' ≫ uX = uE ≫ a) (hZ : b' ≫ uZ = uE ≫ b) (hf : uX ≫ f = f' ≫ uY)
    (hj : uZ ≫ j = j' ≫ uY) (Q : F.obj (.mk (op Y))) :
    ((F.toCategoricalPullbackCompPullIso w w' hX hZ hf hj).hom.app Q).fst =
      (F.isoMapOfCommSq (CommSq.mk hf).op.toLoc).inv.toNatTrans.app Q :=
  -- The composite is unfolded factor by factor; see `map_id_comp_comp_id`.
  map_id_comp_comp_id _ _

/-- The component over `Z'` of the comparison between the pullback of a triple and the triple of a
pullback is the canonical isomorphism `uZ^* j^* Q ≅ j'^* uY^* Q`. -/
@[simp]
lemma toCategoricalPullbackCompPullIso_hom_app_snd (w : a ≫ f = b ≫ j) (w' : a' ≫ f' = b' ≫ j')
    (hX : a' ≫ uX = uE ≫ a) (hZ : b' ≫ uZ = uE ≫ b) (hf : uX ≫ f = f' ≫ uY)
    (hj : uZ ≫ j = j' ≫ uY) (Q : F.obj (.mk (op Y))) :
    ((F.toCategoricalPullbackCompPullIso w w' hX hZ hf hj).hom.app Q).snd =
      (F.isoMapOfCommSq (CommSq.mk hj).op.toLoc).inv.toNatTrans.app Q :=
  -- The composite is unfolded factor by factor; see `map_id_comp_comp_id`.
  map_id_comp_comp_id _ _

end BaseChange

end CategoryTheory.Pseudofunctor
