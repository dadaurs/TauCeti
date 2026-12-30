/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.Cotensor
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.Glue
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsPoint

/-!
# Gluing coherent points of cotensors

Let `M` be a simplicial copresheaf with values in quasicategories on a locally Kan simplicial
category, and let `A` be a simplicial set. The copresheaf `X ↦ Fun(A, M X)^≃` is the limit of the
copresheaves `X ↦ Fun(Δ[k], M X)^≃` over the simplices of `A`, and the same holds for coherent
points along a homotopy coherent diagram.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.CoherentPoint.glue`: the coherent point of
  `X ↦ Fun(A, M X)^≃` given by a compatible family for the simplices of `A`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.CoherentPoint.glue_postcomp`.
* `CategoryTheory.SimplicialCopresheaf.points_ext`: two simplices of the coherent points of
  `X ↦ Fun(A, M X)^≃` over the same diagram are equal if their restrictions to all simplices of
  `A` are.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial Opposite SSet SimplicialNerve

universe v u

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M : SimplicialCopresheaf C}
  [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] {A : SSet.{v}}

/-- The restriction of a simplex of `Fun(K', M X)^≃`, as a simplex of the function complex. -/
lemma cotensorMap_app_val {K K' : SSet.{v}} (k : K ⟶ K') (X : C) {n : SimplexCategoryᵒᵖ}
    (x : ((M.cotensor K').obj X).obj n) : (((M.cotensorMap k).app X).app n x).val =
      ((pre k).app (M.obj X)).app n x.val :=
  Functor.functorHom_ext fun c a ↦ by
    ext y
    exact (M.cotensorMap_app_app k X x a y).trans (pre_app_app_app k x.val a y).symm

/-- A simplex of `Fun(A, M X)^≃` is determined by its restrictions to the simplices of `A`. -/
lemma cotensor_ext {X : C} {n : SimplexCategoryᵒᵖ} {z z' : ((M.cotensor A).obj X).obj n}
    (h : ∀ k (x : A.obj k), ((M.cotensorMap (ofSimplex x)).app X).app n z =
      ((M.cotensorMap (ofSimplex x)).app X).app n z') : z = z' :=
  Subtype.ext (ihom_ext_of_pre fun k x ↦ (cotensorMap_app_val _ X z).symm.trans
    ((congrArg Subtype.val (h k x)).trans (cotensorMap_app_val _ X z')))

/-- A map to `Fun(A, M X)^≃` is determined by its restrictions to the simplices of `A`. -/
lemma cotensor_hom_ext {X : C} {Z : SSet.{v}} {f g : Z ⟶ (M.cotensor A).obj X}
    (h : ∀ k (x : A.obj k), f ≫ (M.cotensorMap (ofSimplex x)).app X =
      g ≫ (M.cotensorMap (ofSimplex x)).app X) : f = g :=
  NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ cotensor_ext fun k x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (h k x) n) z)

section glue

variable (hM : ∀ X, (M.obj X).Quasicategory) {X : C} {Z : SSet.{v}}
  (w : ∀ k (_ : A.obj k), Z ⟶ (M.cotensor (SSet.stdSimplex.obj k.unop)).obj X)
  (hw : ∀ {k k'} (θ : k ⟶ k') (x : A.obj k),
    w k x ≫ (M.cotensorMap (SSet.stdSimplex.map θ.unop)).app X = w k' (A.map θ x))

include hw in
private lemma val_eq {k k'} (θ : k ⟶ k') (x : A.obj k) {n : SimplexCategoryᵒᵖ} (z : Z.obj n) :
    ((w k' (A.map θ x)).app n z).val =
      ((pre (SSet.stdSimplex.map θ.unop)).app (M.obj X)).app n ((w k x).app n z).val :=
  (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app (hw θ x) n) z)).symm.trans
    (cotensorMap_app_val _ X _)

/-- The values of the glued map. -/
private def glueVal (n : SimplexCategoryᵒᵖ) (z : Z.obj n) : ((ihom A).obj (M.obj X)).obj n :=
  ihomGlue (fun k x ↦ ((w k x).app n z).val) fun θ x ↦ val_eq w hw θ x z

private lemma pre_glueVal {n : SimplexCategoryᵒᵖ} (z : Z.obj n) {k : SimplexCategoryᵒᵖ}
    (x : A.obj k) : ((pre (ofSimplex x)).app (M.obj X)).app n (glueVal w hw n z) =
      ((w k x).app n z).val :=
  pre_ihomGlue (fun k x ↦ ((w k x).app n z).val) (fun θ x ↦ val_eq w hw θ x z) x

omit [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] in
private lemma core_map_val {Y : SSet.{v}} {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (x : (Y.core : SSet).obj n) : ((Y.core : SSet).map f x).val = Y.map f x.val :=
  rfl

private lemma glueVal_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (z : Z.obj n) :
    glueVal w hw m (Z.map f z) = ((ihom A).obj (M.obj X)).map f (glueVal w hw n z) := by
  refine ihom_ext_of_pre fun k x ↦ (pre_glueVal w hw (Z.map f z) x).trans ?_
  have h₁ := (congrArg Subtype.val (NatTrans.naturality_apply (w k x) f z)).trans
    (core_map_val f ((w k x).app n z))
  have h₂ := NatTrans.naturality_apply ((pre (ofSimplex x)).app (M.obj X)) f (glueVal w hw n z)
  exact h₁.trans ((congrArg _ (pre_glueVal w hw z x)).symm.trans h₂.symm)

include hM in
private lemma glueVal_mem {n : SimplexCategoryᵒᵖ} (z : Z.obj n) :
    glueVal w hw n z ∈ ((ihom A).obj (M.obj X)).core.obj n :=
  have := hM X
  mem_core_of_pre_mem_core fun k x ↦ by
    rw [pre_glueVal]
    exact ((w k x).app n z).property

/-- The map to `Fun(A, M X)^≃` given by a compatible family of maps for the simplices of `A`. -/
def cotensorGlue : Z ⟶ (M.cotensor A).obj X where
  app n := ↾fun z ↦ ⟨glueVal w hw n z, glueVal_mem hM w hw z⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (glueVal_map w hw f z)

private lemma cotensorMap_cotensorGlue {n k : SimplexCategoryᵒᵖ} (z : Z.obj n) (x : A.obj k) :
    ((M.cotensorMap (ofSimplex x)).app X).app n ((cotensorGlue hM w hw).app n z) =
      (w k x).app n z :=
  Subtype.ext ((cotensorMap_app_val (ofSimplex x) X ((cotensorGlue hM w hw).app n z)).trans
    (pre_glueVal w hw z x))

lemma cotensorGlue_comp {k : SimplexCategoryᵒᵖ} (x : A.obj k) :
    cotensorGlue hM w hw ≫ (M.cotensorMap (ofSimplex x)).app X = w k x :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    cotensorMap_cotensorGlue hM w hw z x)

end glue

namespace CoherentPoint

variable {n : ℕ} {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C}

/-- Coherent points of `X ↦ Fun(A, M X)^≃` are determined by their restrictions to the simplices
of `A`. -/
lemma ext_of_postcomp {a a' : CoherentPoint (M.cotensor A) F}
    (h : ∀ k (x : A.obj k), a.postcomp (M.cotensorMap (ofSimplex x)) =
      a'.postcomp (M.cotensorMap (ofSimplex x))) : a = a' :=
  CoherentPoint.ext fun i ↦ cotensor_hom_ext fun k x ↦ congrArg (fun b ↦ b.app i) (h k x)

variable (hM : ∀ X, (M.obj X).Quasicategory)
  (b : ∀ k (_ : A.obj k), CoherentPoint (M.cotensor (SSet.stdSimplex.obj k.unop)) F)
  (hb : ∀ {k k'} (θ : k ⟶ k') (x : A.obj k),
    (b k x).postcomp (M.cotensorMap (SSet.stdSimplex.map θ.unop)) = b k' (A.map θ x))

include hb in
private lemma app_comp_cotensorMap (i : ULift.{v} (Fin (n + 1))) {k k'} (θ : k ⟶ k')
    (x : A.obj k) : (b k x).app i ≫ (M.cotensorMap (SSet.stdSimplex.map θ.unop)).app _ =
      (b k' (A.map θ x)).app i :=
  congrArg (fun b ↦ b.app i) (hb θ x)

/-- The coherent point of `X ↦ Fun(A, M X)^≃` given by a compatible family for the simplices of
`A`. -/
def glue : CoherentPoint (M.cotensor A) F where
  app i := cotensorGlue hM (fun k x ↦ (b k x).app i) (app_comp_cotensorMap b hb i)
  comp i j h := cotensor_hom_ext fun k x ↦ by
    rw [Category.assoc, cotensorGlue_comp, (b k x).comp i j h, Category.assoc,
      (M.cotensorMap (ofSimplex x)).naturality, lift_whiskerRight_assoc, Category.assoc,
      cotensorGlue_comp]

lemma glue_postcomp {k : SimplexCategoryᵒᵖ} (x : A.obj k) :
    (glue hM b hb).postcomp (M.cotensorMap (ofSimplex x)) = b k x :=
  CoherentPoint.ext fun i ↦ cotensorGlue_comp hM _ (app_comp_cotensorMap b hb i) x

end CoherentPoint

/-- Two simplices of the coherent points of `X ↦ Fun(A, M X)^≃` over the same diagram are equal if
their restrictions to all simplices of `A` are. -/
lemma points_ext {n : SimplexCategoryᵒᵖ} {p p' : (points (M.cotensor A)).obj n}
    (h : (pointsπ _).app n p = (pointsπ _).app n p')
    (h' : ∀ k (x : A.obj k), (M.cotensorMap (ofSimplex x)).pointsMap.app n p =
      (M.cotensorMap (ofSimplex x)).pointsMap.app n p') : p = p' := by
  obtain ⟨F, a⟩ := p
  obtain ⟨F', a'⟩ := p'
  obtain rfl : F = F' := h
  exact congrArg (Sigma.mk F) (CoherentPoint.ext_of_postcomp fun k x ↦
    eq_of_heq (Sigma.mk.inj (h' k x)).2)

end CategoryTheory.SimplicialCopresheaf
