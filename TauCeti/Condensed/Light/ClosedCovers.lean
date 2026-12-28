/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Square
public import TauCeti.Condensed.Light.Hypersheaf
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.ProductContinuity
import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.Condensed.Light.ProductCovers

/-!
# Descent for closed covers by two subsets

Let `X` be a light profinite set which is the union of two closed subsets `E` and `O`. We show that
a hypersheaf `M` on light profinite sets takes the square
```
E ∩ O ----> O
  |         |
  v         v
  E ------> X
```
to a pullback square: `M(X)` is the fibre product of `M(E)` and `M(O)` over `M(E ∩ O)`.

For the proof consider the light profinite sets `Z` over `X` for which the base change of the square
to `Z` is taken to a pullback square. If `Z ⟶ X` factors through `E` or through `O`, then two
opposite edges of the base change are isomorphisms, so `Z` has this property. The property is stable
under finite disjoint unions, since `M` takes them to products. So all terms of the Čech nerve of
the surjection `E ⊔ O ⟶ X` have the property. By descent for this surjection `X` has it as well,
because limits of pullback squares are pullback squares.

## Main result

* `LightProfinite.isBicartesian_of_isPullback`: descent for closed covers by two subsets.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 2 and 3.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory

namespace LightProfinite

variable {X : LightProfinite.{u}}

/-- The fibre product over `X`, as a functor of two variables on the opposite categories. -/
@[simps]
private noncomputable def fibreProduct (X : LightProfinite.{u}) :
    (Over X)ᵒᵖ × (Over X)ᵒᵖ ⥤ LightProfinite.{u}ᵒᵖ where
  obj p := op (pullback p.2.unop.hom p.1.unop.hom)
  map f := (pullback.map _ _ _ _ f.2.unop.left f.1.unop.left (𝟙 X) (by simp) (by simp)).op
  map_id _ := congrArg Quiver.Hom.op (pullback.hom_ext (by simp) (by simp))
  map_comp _ _ := congrArg Quiver.Hom.op (pullback.hom_ext (by simp) (by simp))

/-- The fibre product with a fixed object over `X`. -/
@[simps]
private noncomputable def fibreProductRight (Y : Over X) : Over X ⥤ LightProfinite.{u} where
  obj Z := pullback Z.hom Y.hom
  map f := pullback.map _ _ _ _ f.left (Over.Hom.left (𝟙 Y)) (𝟙 X) (by simp) (by simp)
  map_id _ := pullback.hom_ext (by simp) (by simp)
  map_comp _ _ := pullback.hom_ext (by simp) (by simp)

@[simps]
private noncomputable def fibreProductRightFst (Y : Over X) :
    fibreProductRight Y ⟶ Over.forget X where
  app _ := pullback.fst _ _
  naturality _ _ _ := pullback.lift_fst _ _ _

private lemma equifibered_fibreProductRightFst (Y : Over X) :
    (fibreProductRightFst Y).Equifibered := by
  intro Z Z' f
  have h₁ : (fibreProductRight Y).map f ≫ pullback.snd Z'.hom Y.hom = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have h₂ : ((Over.forget X).map f) ≫ Z'.hom = Z.hom := Over.w f
  have h := (IsPullback.of_hasPullback Z.hom Y.hom).flip
  exact .of_right (h₁₂ := pullback.snd Z'.hom Y.hom) (h₂₂ := Z'.hom) (v₁₃ := Y.hom)
    (Eq.mpr (congrArg₂ (fun a d ↦ IsPullback a (pullback.fst Z.hom Y.hom) Y.hom d) h₁ h₂) h)
    (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback Z'.hom Y.hom).flip

/-- The base change to `Z` of a monomorphism over `X` is an isomorphism if the projection from the
base change of its target factors through its source. -/
private lemma isIso_pullback_map (Z : Over X) {Y Y' : Over X} (e : Y ⟶ Y') [Mono e.left]
    (t : pullback Z.hom Y'.hom ⟶ Y.left) (ht : t ≫ e.left = pullback.snd _ _) :
    IsIso (pullback.map Z.hom Y.hom Z.hom Y'.hom (Over.Hom.left (𝟙 Z)) e.left (𝟙 X) (by simp)
      (by simp)) := by
  have hY : t ≫ Y.hom = pullback.snd _ _ ≫ Y'.hom := by rw [← ht, Category.assoc, Over.w]
  refine ⟨pullback.lift (pullback.fst _ _) t (by rw [hY, pullback.condition]),
    pullback.hom_ext (by simp) ?_, pullback.hom_ext (by simp) (by simp [ht])⟩
  rw [← cancel_mono e.left]
  simp [ht]

variable {C : SSet.{u + 1}} [Quasicategory C] {M : nerve LightProfinite.{u}ᵒᵖ ⟶ C}

/-- The property of an object `Z` over `X` that `M` takes the base change to `Z` of a square `S`
over `X` to a pullback square. -/
private def IsGood (M : nerve LightProfinite.{u}ᵒᵖ ⟶ C) (S : Δ[1] ⊗ Δ[1] ⟶ nerve (Over X)ᵒᵖ)
    (Z : Over X) : Prop :=
  IsPullbackSquare (S ≫ nerveMap (Prod.sectL _ (op Z) ⋙ fibreProduct X) ≫ M)

variable {S : Δ[1] ⊗ Δ[1] ⟶ nerve (Over X)ᵒᵖ}

/-- Disjoint unions of good objects are good. -/
private lemma IsGood.of_isColimit (hM : PreservesCones coverCones M) {I : Type} [Finite I]
    {T : I → Over X} (c : Cofan T)
    (hc : IsColimit (Cofan.mk c.pt.left fun k ↦ (c.inj k).left)) (h : ∀ i, IsGood M S (T i)) :
    IsGood M S c.pt := by
  refine nerve.isPullbackSquare_of_isLimitCone (fibreProduct X) M S
    ((Cofan.op c).whisker (shapeDown.{u} (Discrete I))) (fun Y ↦ ?_) fun j ↦ h _
  obtain ⟨hc'⟩ := nonempty_isColimit_of_equifibered (equifibered_fibreProductRightFst Y.unop) c hc
  have e := nerve.objEquiv_coneVertex_comp ((Cofan.op c).whisker (shapeDown.{u} (Discrete I)))
    (Prod.sectR Y _ ⋙ fibreProduct X) ((Cofan.op (Cofan.mk _ fun k ↦
      (fibreProductRight Y.unop).map (c.inj k))).whisker (shapeDown.{u} (Discrete I)))
    (CategoryTheory.Functor.hext (fun _ ↦ rfl) (by
      rintro ⟨⟨k⟩⟩ ⟨⟨_⟩⟩ ⟨⟨⟨_⟩⟩⟩
      exact heq_of_eq ((Prod.sectR Y _ ⋙ fibreProduct X).map_id _).symm)) rfl fun _ ↦ HEq.rfl
  exact (congrArg IsLimitCone ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) e.symm))).mpr
    (preservesCones_iff_isLimitCone.1 hM _ _ (.inl (.mk _ hc')))

/-- The target of a hypercover with good terms is good. -/
private lemma IsGood.of_isHypercover (hM : PreservesCones coverCones M)
    {U : SimplicialObject.Augmented (Over X)}
    (hU : IsHypercover (((SimplicialObject.Augmented.whiskering _ _).obj (Over.forget X)).obj U))
    (h : ∀ n, IsGood M S (U.left.obj n)) : IsGood M S U.right := by
  let s : Cone (U.left.rightOp : SimplexCategory ⥤ (Over X)ᵒᵖ) :=
    { pt := op U.right, π := U.rightOp.hom }
  refine nerve.isPullbackSquare_of_isLimitCone (fibreProduct X) M S
    (s.whisker (shapeDown.{u} SimplexCategory)) (fun Y ↦ ?_) fun j ↦ h _
  have := preservesCones_iff_isLimitCone.1 hM _ _ (.inr (.mk _
    (hU.of_equifibered (equifibered_fibreProductRightFst Y.unop))))
  have e := nerve.objEquiv_coneVertex_comp (s.whisker (shapeDown.{u} SimplexCategory))
    (Prod.sectR Y _ ⋙ fibreProduct X) ((augmentationCone
      (((SimplicialObject.Augmented.whiskering _ _).obj (fibreProductRight Y.unop)).obj U)).whisker
        (shapeDown.{u} SimplexCategory)) rfl rfl fun _ ↦ HEq.rfl
  exact (congrArg IsLimitCone ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) e.symm))).mpr
    this

/-- If `X` is the union of the images of finitely many objects `Y i` over `X`, and all objects over
the `Y i` are good, then `X` is good. -/
private lemma isGood_id (hM : PreservesCones coverCones M) {I : Type} [Finite I] (Y : I → Over X)
    (hY : ∀ x : X, ∃ i y, (Y i).hom y = x) (h : ∀ i Z, (Z ⟶ Y i) → IsGood M S Z) :
    IsGood M S (Over.mk (𝟙 X)) := by
  let f : Arrow LightProfinite.{u} := Arrow.mk (Sigma.desc fun i ↦ (Y i).hom)
  let U := f.augmentedCechNerve
  have hf : Function.Surjective f.hom := fun x ↦ by
    obtain ⟨i, y, rfl⟩ := hY x
    refine ⟨Sigma.ι (fun i ↦ (Y i).left) i y, ?_⟩
    rw [← ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom (Limits.Sigma.ι_comp_desc (fun i ↦ (Y i).hom) i) y
  let V : SimplicialObject.Augmented (Over X) :=
    { left := Over.lift U.left U.hom
      right := Over.mk (𝟙 X)
      hom := { app := fun n ↦ Over.homMk (U.hom.app n), naturality := fun _ _ _ ↦
        Over.OverMorphism.ext (U.hom.naturality _) } }
  refine IsGood.of_isHypercover hM (U := V) (isHypercover_augmentedCechNerve f hf) fun n ↦ ?_
  let t : U.left.obj n ⟶ ∐ fun i ↦ (Y i).left := WidePullback.π (fun _ ↦ f.hom) 0
  have ht : t ≫ Sigma.desc (fun i ↦ (Y i).hom) = U.hom.app n :=
    WidePullback.π_arrow (fun _ ↦ f.hom) 0
  let c : Cofan fun i ↦ Over.mk (pullback.fst t (Sigma.ι _ i) ≫ U.hom.app n) :=
    Cofan.mk (Over.mk (U.hom.app n)) fun i ↦ Over.homMk (pullback.fst t (Sigma.ι _ i))
  have hc : Nonempty (IsColimit (Cofan.mk c.pt.left fun k ↦ (c.inj k).left)) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).2
      (FinitaryPreExtensive.isIso_sigmaDesc_fst _ t inferInstance)
  refine IsGood.of_isColimit hM c hc.some fun i ↦ h i _ (Over.homMk (pullback.snd _ _) ?_)
  have hi : Sigma.ι (fun i ↦ (Y i).left) i ≫ Sigma.desc (fun i ↦ (Y i).hom) = (Y i).hom :=
    Limits.Sigma.ι_comp_desc _ i
  exact (congrArg _ hi.symm).trans ((pullback.condition_assoc _).symm.trans (congrArg _ ht))

/-- **Descent for closed covers by two subsets.** Let `X` be the union of two closed subsets `E` and
`O` with intersection `P`. A hypersheaf `M` on light profinite sets, with values in a quasicategory
`C`, takes the square formed by `P`, `E`, `O` and `X` to a pullback square. -/
theorem isBicartesian_of_isPullback (hM : PreservesCones coverCones M) {P E O : LightProfinite.{u}}
    {p : P ⟶ E} {q : P ⟶ O} {e : E ⟶ X} {o : O ⟶ X} (h : IsPullback p q e o) [Mono e] [Mono o]
    (hX : ∀ x : X, x ∈ Set.range e ∨ x ∈ Set.range o) :
    HomotopyCategory.IsBicartesian ((HomotopyCategory.ofNerveMap M).map e.op)
      ((HomotopyCategory.ofNerveMap M).map o.op) ((HomotopyCategory.ofNerveMap M).map p.op)
        ((HomotopyCategory.ofNerveMap M).map q.op) := by
  let e' : Over.mk e ⟶ Over.mk (𝟙 X) := Over.homMk e
  let o' : Over.mk o ⟶ Over.mk (𝟙 X) := Over.homMk o
  let p' : Over.mk (p ≫ e) ⟶ Over.mk e := Over.homMk p
  let q' : Over.mk (p ≫ e) ⟶ Over.mk o := Over.homMk q h.w.symm
  obtain ⟨S, hS⟩ := nerve.exists_square_hasEdges (a := e'.op) (b := o'.op) (f := p'.op)
    (g := q'.op) (by
      rw [← op_comp, ← op_comp]
      exact congrArg _ (Over.OverMorphism.ext h.w))
  -- The edges of the image of the square under base change to an object over `X`.
  let F (Z : Over X) := Prod.sectL _ (op Z) ⋙ fibreProduct X
  have hE (Z : Over X) := (nerve.hasEdges_comp_nerveMap hS (F Z)).map M
  have hiso (Z : Over X) {Y Y' : Over X} (r : Y ⟶ Y') [Mono r.left]
      (t : pullback Z.hom Y'.hom ⟶ Y.left) (ht : t ≫ r.left = pullback.snd _ _) :
      ((nerve.edgeMk ((F Z).map r.op)).map M).IsEquivalence := by
    refine Edge.IsEquivalence.map ((nerve.isEquivalence_edgeMk_iff _).2 ?_) M
    exact @isIso_op _ _ _ _ _ (isIso_pullback_map Z r t ht)
  have : Mono e'.left := inferInstanceAs (Mono e)
  have : Mono o'.left := inferInstanceAs (Mono o)
  have : Mono p'.left := (MorphismProperty.monomorphisms _).of_isPullback h.flip ‹Mono o›
  have : Mono q'.left := (MorphismProperty.monomorphisms _).of_isPullback h ‹Mono e›
  have h₁ (Z : Over X) {Y : LightProfinite.{u}} (y : Y ⟶ X) (z : Z ⟶ Over.mk y) :
      (pullback.fst Z.hom (𝟙 X) ≫ z.left) ≫ y = pullback.snd _ _ := by
    have hz : z.left ≫ y = Z.hom := Over.w z
    rw [Category.assoc, hz, pullback.condition]
    exact Category.comp_id _
  have hEgood (Z : Over X) (z : Z ⟶ Over.mk e) : IsGood M S Z := by
    have hz : z.left ≫ e = Z.hom := Over.w z
    have h₂ : (pullback.fst Z.hom o ≫ z.left) ≫ e = pullback.snd _ _ ≫ o := by
      rw [Category.assoc, hz, pullback.condition]
    exact (square.isPullbackSquare_iff_isEquivalence_edgeFst
      ((Edge.isEquivalence_iff_of_edge_eq (hE Z).edgeFst_one).2
        (hiso Z q' (h.lift _ _ h₂) (h.lift_snd _ _ _)))).2
          ((Edge.isEquivalence_iff_of_edge_eq (hE Z).edgeFst_zero).2 (hiso Z e' _ (h₁ Z e z)))
  have hOgood (Z : Over X) (z : Z ⟶ Over.mk o) : IsGood M S Z := by
    have hz : z.left ≫ o = Z.hom := Over.w z
    have h₂ : pullback.snd _ _ ≫ e = (pullback.fst Z.hom e ≫ z.left) ≫ o := by
      rw [Category.assoc, hz, pullback.condition]
    refine (square.isPullbackSquare_flip_iff ((S ≫ nerveMap (F Z)) ≫ M)).1
      ((square.isPullbackSquare_iff_isEquivalence_edgeFst
        ((Edge.isEquivalence_iff_of_edge_eq (.trans (by simp) (hE Z).edgeSnd_one)).2
          (hiso Z p' (h.lift _ _ h₂) (h.lift_fst _ _ _)))).2
            ((Edge.isEquivalence_iff_of_edge_eq (.trans (by simp) (hE Z).edgeSnd_zero)).2
              (hiso Z o' _ (h₁ Z o z))))
  have hgood := isGood_id hM (S := S) (fun b : Bool ↦ if b then Over.mk e else Over.mk o)
    (fun x ↦ ?_) fun b ↦ ?_
  · have hb := hgood.isBicartesian (hE _)
    let i (Y : Over X) : (HomotopyCategory.ofNerveMap M).obj ((F (Over.mk (𝟙 X))).obj (op Y)) ≅
        (HomotopyCategory.ofNerveMap M).obj (op Y.left) :=
      (HomotopyCategory.ofNerveMap M).mapIso (asIso (pullback.snd (𝟙 X) Y.hom)).op.symm
    have hi {Y Y' : Over X} (r : Y ⟶ Y') :
        (HomotopyCategory.ofNerveMap M).map ((F (Over.mk (𝟙 X))).map r.op) ≫ (i Y).hom =
          (i Y').hom ≫ (HomotopyCategory.ofNerveMap M).map r.left.op := by
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
      refine ((HomotopyCategory.ofNerveMap M).map_comp _ _).symm.trans (.trans ?_
        ((HomotopyCategory.ofNerveMap M).map_comp _ _))
      exact congrArg (fun k ↦ (HomotopyCategory.ofNerveMap M).map (Quiver.Hom.op k))
        (pullback.lift_snd _ _ _)
    exact hb.of_iso (i _) (i _) (i _) (i _) (hi e') (hi o') (hi p') (hi q')
  · obtain ⟨y, hy⟩ | ⟨y, hy⟩ := hX x
    · exact ⟨true, y, hy⟩
    · exact ⟨false, y, hy⟩
  · cases b
    · exact hOgood
    · exact hEgood

end LightProfinite
