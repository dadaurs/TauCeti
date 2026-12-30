/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModelLift
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeightedHom
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
public import Mathlib.CategoryTheory.Comma.Arrow
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HomotopyUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Functors to the strict model given by pushforwards along arrows

Let `q : E ⟶ N(C)` be a map with strict model `S : C ⥤ SSet`, and let `w : W ⟶ N(C)` be a
simplicial set over the nerve of `C`. We consider maps `T` which assign to an object `x` of `W` and
an arrow `f : w x ⟶ d` an object `T(x, f)` of `E` over `d`, such that `T(x, f) ⟶ T(x, f ≫ g)` is
coCartesian. Such a map gives a functor `W ⟶ ∫ S` over `N(C)`, which sends `x` to the coCartesian
section `f ↦ T(x, f)` over the category under `w x`. Two such maps `T` and `T'` give equivalent
functors if `T(x, 𝟙) = T'(x, 𝟙)`.

## Main definitions

* `SSet.arrowSource w`: pairs of an object `x` of `W` and an arrow `f : w x ⟶ d`.
* `SSet.IsArrowPushforward q T`: the condition on `T`.
* `SSet.IsArrowPushforward.functor`: the functor to the weighted nerve of the strict model.
* `SSet.IsArrowPushforward.exists_homotopy_functor_of_comp_eq`: the uniqueness of the functor.

## References

* J. Lurie, *Higher Topos Theory*, §3.2.5 and Proposition 3.2.5.18.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open CategoryTheory.Functor

namespace SSet

variable {C : Type u} [SmallCategory C]

section ArrowPair

/-- The composite of arrows into and out of `b`. -/
@[expose, simps]
def underOverComp (b : C) : Under b × Over b ⥤ Arrow C where
  obj p := Arrow.mk (p.2.hom ≫ p.1.hom)
  map f := Arrow.homMk f.2.left f.1.right

private lemma arrowHomMk_eq {X Y X' Y' : C} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'} (hf : f = f')
    (hg : g = g') {u : X ⟶ X'} {v : Y ⟶ Y'} (w : u ≫ g = f ≫ v) (w' : u ≫ g' = f' ≫ v) :
    (Arrow.homMk u v w : Arrow.mk f ⟶ Arrow.mk g) =
      eqToHom (congrArg Arrow.mk hf) ≫ (Arrow.homMk u v w' : Arrow.mk f' ⟶ Arrow.mk g') ≫
        eqToHom (congrArg Arrow.mk hg).symm := by
  subst hf hg
  simp

private lemma underOverComp_naturality {b b' : C} (f : b ⟶ b') :
    (Under.map f).prod (𝟭 (Over b)) ⋙ underOverComp b =
      (𝟭 (Under b')).prod (Over.map f) ⋙ underOverComp b' :=
  CategoryTheory.Functor.ext (fun _ ↦ congrArg Arrow.mk (Category.assoc _ _ _).symm)
    fun _ _ _ ↦ arrowHomMk_eq (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm _ _

/-- The composite of strings of arrows into and out of `b`. -/
@[expose]
def arrowComp (b : C) : nerve (Under b) ⊗ nerve (Over b) ⟶ nerve (Arrow C) where
  app _ := ↾fun p ↦ Functor.prod' p.1 p.2 ⋙ underOverComp b
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma arrowComp_left (b : C) :
    arrowComp b ≫ nerveMap Arrow.leftFunc = snd _ _ ≫ nerve.overForget b := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  exact (nerve.overForget_app b p.2).symm

@[reassoc (attr := simp)]
lemma arrowComp_right (b : C) :
    arrowComp b ≫ nerveMap Arrow.rightFunc = fst _ _ ≫ nerveMap (Under.forget b) := (rfl)

lemma lift_const_arrowComp {V : SSet.{u}} (b : C) :
    CartesianMonoidalCategory.lift (SSet.const (weightedNerve.underId b))
      (SSet.const (nerveEquiv.symm (Over.mk (𝟙 b)) : (nerve (Over b)) _⦋0⦌) : V ⟶ _) ≫ arrowComp b =
        SSet.const (nerveEquiv.symm (Arrow.mk (𝟙 b ≫ 𝟙 b)) : (nerve (Arrow C)) _⦋0⦌) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (by ext <;> rfl)

@[reassoc]
lemma whiskerRight_arrowComp {b b' : C} (f : b ⟶ b') : nerveMap (Under.map f) ▷ _ ≫ arrowComp b =
    _ ◁ nerveMap (Over.map f) ≫ arrowComp b' := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  exact congrArg (Functor.prod' p.1 p.2 ⋙ ·) (underOverComp_naturality f)

variable {W W' : SSet.{u}} (w : W ⟶ nerve C)

/-- Pairs of an object `x` of `W` and an arrow out of its image in `C`. -/
noncomputable abbrev arrowSource : SSet.{u} := pullback w (nerveMap (Arrow.leftFunc (C := C)))

/-- The object of `W` in a pair. -/
noncomputable abbrev arrowSourceFst : arrowSource w ⟶ W := pullback.fst _ _

/-- The arrow in a pair. -/
noncomputable abbrev arrowSourceSnd : arrowSource w ⟶ nerve (Arrow C) := pullback.snd _ _

/-- The pair of `x` and the composite of an arrow `w x ⟶ b` with an arrow `b ⟶ d`. -/
noncomputable def arrowPair (b : C) : nerve (Under b) ⊗ (overPullback w).obj b ⟶ arrowSource w :=
  pullback.lift (snd _ _ ≫ pullback.fst _ _) (_ ◁ pullback.snd _ _ ≫ arrowComp b) (by
    rw [Category.assoc, Category.assoc, arrowComp_left, whiskerLeft_snd_assoc, pullback.condition])

@[reassoc (attr := simp)]
lemma arrowPair_fst (b : C) : arrowPair w b ≫ pullback.fst _ _ =
    snd _ ((overPullback w).obj b) ≫ pullback.fst w (nerve.overForget b) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma arrowPair_snd (b : C) : arrowPair w b ≫ pullback.snd _ _ =
    _ ◁ pullback.snd w (nerve.overForget b) ≫ arrowComp b :=
  pullback.lift_snd _ _ _

@[reassoc]
lemma whiskerRight_arrowPair {b b' : C} (f : b ⟶ b') :
    nerveMap (Under.map f) ▷ _ ≫ arrowPair w b =
      _ ◁ (overPullback w).map f ≫ arrowPair w b' := by
  ext1
  · rw [Category.assoc, Category.assoc, arrowPair_fst, arrowPair_fst, whiskerRight_snd_assoc,
      whiskerLeft_snd_assoc, overPullback_map_fst]
  · rw [Category.assoc, Category.assoc, arrowPair_snd, arrowPair_snd, ← whisker_exchange_assoc,
      whiskerRight_arrowComp, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, overPullback_map_snd]

variable {w} in
/-- The map on pairs induced by a map over `N(C)`. -/
noncomputable def arrowSourceMap {w' : W' ⟶ nerve C} (i : W' ⟶ W) (h : i ≫ w = w') :
    arrowSource w' ⟶ arrowSource w :=
  pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _) (by
    rw [Category.assoc, h, pullback.condition])

variable {w} in
@[reassoc (attr := simp)]
lemma arrowSourceMap_fst {w' : W' ⟶ nerve C} (i : W' ⟶ W) (h : i ≫ w = w') :
    arrowSourceMap i h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ i := pullback.lift_fst _ _ _

variable {w} in
@[reassoc (attr := simp)]
lemma arrowSourceMap_snd {w' : W' ⟶ nerve C} (i : W' ⟶ W) (h : i ≫ w = w') :
    arrowSourceMap i h ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

/-- The pair of an object `(x, f)` over `b` and the arrow `f`. -/
noncomputable def arrowOverPair (b : C) :
    (overPullback w).obj b ⟶ arrowSource w :=
  CartesianMonoidalCategory.lift (SSet.const (weightedNerve.underId b)) (𝟙 _) ≫ arrowPair w b

lemma arrowOverPair_def (b : C) : arrowOverPair w b =
    CartesianMonoidalCategory.lift (SSet.const (weightedNerve.underId b)) (𝟙 _) ≫ arrowPair w b :=
  (rfl)

@[reassoc]
lemma arrowOverPair_fst (b : C) :
    arrowOverPair w b ≫ arrowSourceFst w = pullback.fst w (nerve.overForget b) := by
  rw [arrowOverPair, Category.assoc, arrowPair_fst, lift_snd_assoc, Category.id_comp]

/-- The functor `c ↦ 𝟙 c`. -/
@[expose, simps]
def idArrow : C ⥤ Arrow C where
  obj c := Arrow.mk (𝟙 c)
  map f := Arrow.homMk f f

/-- The pairs of an object and an identity. -/
noncomputable def arrowSourceId : W ⟶ arrowSource w :=
  pullback.lift (𝟙 _) (w ≫ nerveMap idArrow) (Category.id_comp _)

@[reassoc (attr := simp)]
lemma arrowSourceId_fst : arrowSourceId w ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc]
lemma arrowSourceId_snd : arrowSourceId w ≫ arrowSourceSnd w = w ≫ nerveMap idArrow :=
  pullback.lift_snd _ _ _

/-- The transformation `𝟙 ⟶ f`. -/
private def idArrowTrans : Arrow.leftFunc ⋙ idArrow ⟶ 𝟭 (Arrow C) where
  app f := Arrow.homMk (𝟙 f.left) f.hom
  naturality f g φ := Arrow.hom_ext _ _ ((Category.comp_id φ.left).trans
    (Category.id_comp φ.left).symm) (Arrow.w φ)

private lemma idArrowTrans_h_left : (idArrowTrans (C := C)).nerveHomotopy.h ≫
    nerveMap Arrow.leftFunc = fst _ _ ≫ nerveMap Arrow.leftFunc := by
  rw [← NatTrans.nerveHomotopy_whiskerRight_h]
  have : Functor.whiskerRight (idArrowTrans (C := C)) Arrow.leftFunc =
    𝟙 (Arrow.leftFunc (C := C)) := rfl
  rw [this]
  exact NatTrans.nerveHomotopy_id_h _

/-- The pairs contract to the pairs of an object and an identity, over `W`. -/
private noncomputable def contraction :
    Homotopy (arrowSourceFst w ≫ arrowSourceId w) (𝟙 (arrowSource w)) := by
  refine .mk' (pullback.lift (fst _ _ ≫ arrowSourceFst w)
    (arrowSourceSnd w ▷ _ ≫ (idArrowTrans (C := C)).nerveHomotopy.h) (by
      rw [Category.assoc, Category.assoc, idArrowTrans_h_left, whiskerRight_fst_assoc,
        pullback.condition])) ?_ ?_
  · ext1
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, arrowSourceId_fst, Category.comp_id,
        ← Category.assoc, ι₀_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₀_comp_assoc, Homotopy.h₀, Category.assoc]
      refine Eq.trans ?_ (congrArg (arrowSourceFst w ≫ ·) (arrowSourceId_snd w)).symm
      rw [← Category.assoc, pullback.condition, Category.assoc]
      rfl
  · ext1
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ι₁_fst]
    · rw [Category.assoc, pullback.lift_snd, ι₁_comp_assoc, Homotopy.h₁, Category.id_comp]
      exact Category.comp_id _

@[reassoc]
private lemma contraction_h_fst :
    (contraction w).h ≫ pullback.fst _ _ = fst _ _ ≫ arrowSourceFst w :=
  pullback.lift_fst _ _ _

@[reassoc]
private lemma contraction_h_snd : (contraction w).h ≫ pullback.snd _ _ =
    arrowSourceSnd w ▷ _ ≫ (idArrowTrans (C := C)).nerveHomotopy.h :=
  pullback.lift_snd _ _ _

variable {w} in
private lemma whiskerRight_contraction_h {w' : W' ⟶ nerve C} (i : W' ⟶ W) (h : i ≫ w = w') :
    arrowSourceMap i h ▷ _ ≫ (contraction w).h = (contraction w').h ≫ arrowSourceMap i h := by
  ext1
  · rw [Category.assoc, Category.assoc, contraction_h_fst, whiskerRight_fst_assoc,
      arrowSourceMap_fst, contraction_h_fst_assoc]
  · rw [Category.assoc, Category.assoc, contraction_h_snd, arrowSourceMap_snd,
      contraction_h_snd, ← comp_whiskerRight_assoc, arrowSourceMap_snd]

variable {w} in
instance {w' : W' ⟶ nerve C} (i : W' ⟶ W) [Mono i] (h : i ≫ w = w') :
    Mono (arrowSourceMap i h) where
  right_cancellation a b hab := by
    ext1
    · rw [← cancel_mono i, Category.assoc, Category.assoc, ← arrowSourceMap_fst i h,
        reassoc_of% hab]
    · rw [← arrowSourceMap_snd i h, reassoc_of% hab]

end ArrowPair

variable {W W' E : SSet.{u}} {w : W ⟶ nerve C} {q : E ⟶ nerve C}

variable (q) in
/-- A map `T` which assigns to an object `x` of `W` and an arrow `f : w x ⟶ d` an object of `E` over
`d`, such that the edges `T(x, f) ⟶ T(x, f ≫ g)` are coCartesian. -/
structure IsArrowPushforward (T : arrowSource w ⟶ E) : Prop where
  comp_eq : T ≫ q = arrowSourceSnd w ≫ nerveMap Arrow.rightFunc
  isCoCartesian {z z' : (arrowSource w) _⦋0⦌} (e : Edge z z')
    (he : (e.map (arrowSourceFst w)).edge = W.σ 0 ((arrowSourceFst w).app _ z)) :
    (e.map T).IsCoCartesian q

namespace IsArrowPushforward

variable {T : arrowSource w ⟶ E} (hT : IsArrowPushforward q T)

include hT in
lemma arrowSourceMap_comp {w' : W' ⟶ nerve C} (i : W' ⟶ W) (h : i ≫ w = w') :
    IsArrowPushforward q (arrowSourceMap i h ≫ T) where
  comp_eq := by rw [Category.assoc, hT.comp_eq, arrowSourceMap_snd_assoc]
  isCoCartesian {z z'} e he := by
    refine (hT.isCoCartesian (e.map (arrowSourceMap i h)) ?_).of_edge_eq rfl
    have h₁ (n : SimplexCategoryᵒᵖ) (x : (arrowSource w').obj n) :
        (arrowSourceFst w).app _ ((arrowSourceMap i h).app _ x) =
          i.app _ ((arrowSourceFst w').app _ x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (arrowSourceMap_fst i h) n) x
    rw [Edge.map_edge, Edge.map_edge, h₁, h₁]
    exact (congrArg _ he).trans (σ_naturality_apply i 0 _)

include hT in
private lemma arrowPair_comp (b : C) : (arrowPair w b ≫ T) ≫ q =
    fst _ _ ≫ nerveMap (Under.forget b) := by
  rw [Category.assoc, hT.comp_eq, arrowPair_snd_assoc, arrowComp_right, whiskerLeft_fst_assoc]
  rfl

include hT in
private lemma isCoCartesian_map_arrowPair (b : C) (z : ((overPullback w).obj b) _⦋0⦌)
    ⦃x y : (nerve (Under b)) _⦋0⦌⦄ (e : Edge x y) :
    (e.map (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫
      arrowPair w b ≫ T)).IsCoCartesian q := by
  refine (hT.isCoCartesian (e.map (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫
    arrowPair w b)) ?_).of_edge_eq rfl
  have h : (CartesianMonoidalCategory.lift (𝟙 (nerve (Under b))) (SSet.const z) ≫
      arrowPair w b) ≫ pullback.fst _ _ =
        SSet.const ((pullback.fst w (nerve.overForget b)).app _ z) := by
    rw [Category.assoc, arrowPair_fst, lift_snd_assoc, const_comp]
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge).trans ?_
  refine (const_app_one _ _).trans ((Edge.id_edge _).trans (congrArg _ ?_))
  exact Eq.trans (by simp) h₀.symm

/-- The strict natural transformation to the strict model: over `b`, it sends an object `x` and an
arrow `f : w x ⟶ b` to the section `g ↦ T(x, f ≫ g)`. -/
noncomputable def toStrictModel : overPullback w ⟶ strictModel q where
  app b := strictModel.homMk (arrowPair w b ≫ T) (hT.arrowPair_comp b)
    (hT.isCoCartesian_map_arrowPair b)
  naturality b b' f := strictModel.hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, strictModel.whiskerLeft_homMk_universal,
      strictModel.whiskerLeft_map_universal, whisker_exchange_assoc,
      strictModel.whiskerLeft_homMk_universal, whiskerRight_arrowPair_assoc])

@[reassoc (attr := simp)]
lemma whiskerLeft_toStrictModel_universal (b : C) :
    nerve (Under b) ◁ hT.toStrictModel.app b ≫ strictModel.universal q b = arrowPair w b ≫ T := by
  dsimp only [toStrictModel]
  rw [strictModel.whiskerLeft_homMk_universal]

/-- **The functor to the weighted nerve of the strict model** given by pushforwards along arrows. -/
noncomputable def functor : W ⟶ (strictModel q).weightedNerve :=
  toWeightedNerve w ≫ weightedNerve.map hT.toStrictModel

lemma functor_def : hT.functor = toWeightedNerve w ≫ weightedNerve.map hT.toStrictModel := (rfl)

@[reassoc (attr := simp)]
lemma functor_π : hT.functor ≫ weightedNerve.π _ = w := by
  rw [functor, Category.assoc, weightedNerve.map_π, toWeightedNerve_π]

private lemma push_comp_functor {V : SSet.{u}} {b : C} (v : V ⟶ W) (t : V ⟶ nerve (Over b))
    (h : v ≫ w = t ≫ nerve.overForget b) :
    weightedNerve.push (v ≫ hT.functor) t (by rw [Category.assoc, functor_π, h]) =
      pullback.lift v t h ≫ hT.toStrictModel.app b := by
  refine (weightedNerve.push_congr₂ (Category.assoc v _ _).symm rfl _).trans ?_
  rw [← weightedNerve.push_comp_app _ _ (by rw [Category.assoc, toWeightedNerve_π, h]),
    weightedNerve.push_comp_toWeightedNerve]

/-- The characterization of the functor. -/
lemma eq_functor {F : W ⟶ (strictModel q).weightedNerve} (hF : F ≫ weightedNerve.π _ = w)
    (h : ∀ b, nerve (Under b) ◁ weightedNerve.push
      (pullback.fst w (nerve.overForget b) ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, hF, pullback.condition]) ≫ strictModel.universal q b =
        arrowPair w b ≫ T) : F = hT.functor := by
  refine weightedNerve.hom_ext_push (hF.trans hT.functor_π.symm) fun n v b t ht ↦ ?_
  have ht' : v ≫ w = t ≫ nerve.overForget b := by rw [← ht, hF]
  refine Eq.trans ?_ (hT.push_comp_functor _ _ ht').symm
  have h₁ : weightedNerve.push (pullback.fst w (nerve.overForget b) ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, hF, pullback.condition]) = hT.toStrictModel.app b :=
    strictModel.hom_ext ((h b).trans (hT.whiskerLeft_toStrictModel_universal b).symm)
  rw [← h₁, weightedNerve.comp_push]
  exact weightedNerve.push_congr₂ (by rw [pullback.lift_fst_assoc])
    (pullback.lift_snd _ _ _).symm _

/-- The functor is natural in `W`. -/
lemma comp_functor {w' : W' ⟶ nerve C} (i : W' ⟶ W) (h : i ≫ w = w') :
    i ≫ hT.functor = (hT.arrowSourceMap_comp i h).functor := by
  subst h
  refine eq_functor _ (by rw [Category.assoc, functor_π]) fun b ↦ ?_
  let k : (overPullback (i ≫ w)).obj b ⟶ (overPullback w).obj b :=
    pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])
  have h₁ : weightedNerve.push (pullback.fst (i ≫ w) (nerve.overForget b) ≫ i ≫ hT.functor)
      (pullback.snd _ _) (by rw [Category.assoc, Category.assoc, functor_π, pullback.condition]) =
        k ≫ hT.toStrictModel.app b :=
    (weightedNerve.push_congr₂ (Category.assoc _ _ _).symm rfl _).trans
      (hT.push_comp_functor _ _ (by rw [Category.assoc, pullback.condition]))
  have h₂ : _ ◁ k ≫ arrowPair w b = arrowPair (i ≫ w) b ≫ arrowSourceMap i rfl := by
    ext1
    · rw [Category.assoc, Category.assoc, arrowPair_fst, arrowSourceMap_fst, arrowPair_fst_assoc,
        whiskerLeft_snd_assoc, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, arrowPair_snd, arrowSourceMap_snd, arrowPair_snd,
        ← MonoidalCategory.whiskerLeft_comp_assoc, pullback.lift_snd]
  rw [h₁, MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_toStrictModel_universal,
    reassoc_of% h₂]

lemma functor_congr {T' : arrowSource w ⟶ E} (hT' : IsArrowPushforward q T') (h : T = T') :
    hT.functor = hT'.functor := by
  subst h
  rfl

lemma toStrictModel_app_eval_ι (b : C) :
    hT.toStrictModel.app b ≫ strictModel.eval q b ≫ (fiber q _).ι = arrowOverPair w b ≫ T := by
  have h : hT.toStrictModel.app b ≫
      CartesianMonoidalCategory.lift (SSet.const (weightedNerve.underId b)) (𝟙 _) =
        CartesianMonoidalCategory.lift (SSet.const (weightedNerve.underId b)) (𝟙 _) ≫
          nerve (Under b) ◁ hT.toStrictModel.app b := by
    rw [lift_whiskerLeft, Category.id_comp, CartesianMonoidalCategory.comp_lift, comp_const,
      Category.comp_id]
  rw [strictModel.eval_ι, reassoc_of% h, whiskerLeft_toStrictModel_universal, arrowOverPair,
    Category.assoc]

/-- The functor sends an edge `e` of `W` to a coCartesian edge if `T` sends the edges over `e` to
coCartesian edges. -/
lemma isCoCartesian_map_functor [CoCartesianFibration q] {x y : W _⦋0⦌} (e : Edge x y)
    (h : ∀ {z z' : (arrowSource w) _⦋0⦌} (e' : Edge z z'),
      (e'.map (arrowSourceFst w)).edge = e.edge → (e'.map T).IsCoCartesian q) :
    (e.map hT.functor).IsCoCartesian (weightedNerve.π (strictModel q)) := by
  rw [weightedNerve.isCoCartesian_iff]
  let s := (toWeightedNerve w).app _ e.edge
  let b := s.base.obj 1
  let e₁ : Edge (X := (overPullback w).obj b) _ _ := Edge.mk' (s.fib 1)
  have h₁ : ((e₁.map (arrowOverPair w b)).map (arrowSourceFst w)).edge = e.edge := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowOverPair_fst w b) _) _).trans
      ((fst_toWeightedNerve_app_fib w e.edge 1).trans ?_)
    have h : SimplexCategory.subinterval 0 1 (by simp) = 𝟙 ⦋1⦌ := by
      ext i
      fin_cases i <;> rfl
    exact (congrArg (fun k ↦ W.map k.op e.edge) h).trans
      (ConcreteCategory.congr_hom (W.map_id (op ⦋1⦌)) e.edge)
  let v : (nerve C) _⦋0⦌ := nerveEquiv.symm b
  have h₃ : (((e₁.map (hT.toStrictModel.app b)).map (strictModel.eval q b)).map
      (fiber q v).ι).IsCoCartesian q :=
    (h _ h₁).of_edge_eq
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hT.toStrictModel_app_eval_ι b) _)
        e₁.edge).symm
  refine (Edge.isEquivalence_iff_of_edge_eq (e := e₁.map (hT.toStrictModel.app b)) ?_).1
    (((QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨(strictModel q).obj b, inferInstance⟩)
    (Y := ⟨fiber q v, inferInstance⟩) (p := ObjectProperty.homMk (strictModel.eval q b))
    ((strictModel.rlp_eval q b))).isEquivalence_map_iff (e₁.map (hT.toStrictModel.app b))).1
      h₃.isEquivalence_of_map_fiber_ι)
  rfl

section Homotopy

/-- Pairs for the projection `W × Δ[1] ⟶ N(C)`. -/
private noncomputable def arrowCylinder (w : W ⟶ nerve C) :
    arrowSource (fst W Δ[1] ≫ w) ⟶ arrowSource w ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (arrowSourceMap (fst _ _) rfl) (arrowSourceFst _ ≫ snd _ _)

private lemma ι₀_arrowCylinder : arrowSourceMap (w := fst W Δ[1] ≫ w) (w' := w) ι₀
    (by rw [ι₀_fst_assoc]) ≫ arrowCylinder w = ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [arrowCylinder, Category.assoc, lift_fst, ι₀_fst]
    ext1
    · rw [Category.assoc, arrowSourceMap_fst, arrowSourceMap_fst_assoc, ι₀_fst, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, arrowSourceMap_snd, arrowSourceMap_snd, Category.id_comp]
  · rw [arrowCylinder, Category.assoc, lift_snd, arrowSourceMap_fst_assoc, ι₀_snd, ι₀_snd,
      comp_const]

private lemma ι₁_arrowCylinder : arrowSourceMap (w := fst W Δ[1] ≫ w) (w' := w) ι₁
    (by rw [ι₁_fst_assoc]) ≫ arrowCylinder w = ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [arrowCylinder, Category.assoc, lift_fst, ι₁_fst]
    ext1
    · rw [Category.assoc, arrowSourceMap_fst, arrowSourceMap_fst_assoc, ι₁_fst, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, arrowSourceMap_snd, arrowSourceMap_snd, Category.id_comp]
  · rw [arrowCylinder, Category.assoc, lift_snd, arrowSourceMap_fst_assoc, ι₁_snd, ι₁_snd,
      comp_const]

private lemma whiskerRight_arrowCylinder (i : W' ⟶ W) :
    arrowSourceMap (w := fst W Δ[1] ≫ w) (w' := fst W' Δ[1] ≫ i ≫ w) (i ▷ Δ[1])
      (by rw [whiskerRight_fst_assoc]) ≫ arrowCylinder w =
        arrowCylinder (i ≫ w) ≫ arrowSourceMap i rfl ▷ _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, whiskerRight_fst, arrowCylinder, arrowCylinder, lift_fst,
      lift_fst_assoc]
    ext1
    · rw [Category.assoc, Category.assoc, arrowSourceMap_fst, arrowSourceMap_fst,
        arrowSourceMap_fst_assoc, arrowSourceMap_fst_assoc, whiskerRight_fst]
    · rw [Category.assoc, Category.assoc, arrowSourceMap_snd, arrowSourceMap_snd,
        arrowSourceMap_snd, arrowSourceMap_snd]
  · rw [Category.assoc, Category.assoc, whiskerRight_snd, arrowCylinder, arrowCylinder, lift_snd,
      lift_snd, arrowSourceMap_fst_assoc, whiskerRight_snd]

variable {T' : arrowSource w ⟶ E} (hT' : IsArrowPushforward q T')

include hT hT' in
/-- Two families of pushforwards which agree on the identity arrows are equivalent. -/
private lemma exists_homotopy_pushforward [CoCartesianFibration q]
    (h : arrowSourceId w ≫ T = arrowSourceId w ≫ T') (i : W' ⟶ W) [Mono i]
    (hi : arrowSourceMap i rfl ≫ T = arrowSourceMap i rfl ≫ T') :
    ∃ L : Homotopy T T', L.h ≫ q = fst _ _ ≫ T ≫ q ∧ (∀ x, (L.component x).IsEquivalence) ∧
      arrowSourceMap i rfl ▷ _ ≫ L.h = fst _ _ ≫ arrowSourceMap i rfl ≫ T := by
  let H := contraction w
  have hH := contraction_h_fst w
  have hc (z : (arrowSource w) _⦋0⦌) : ((H.component z).map (arrowSourceFst w)).edge =
      W.σ 0 ((arrowSourceFst w).app _ ((arrowSourceFst w ≫ arrowSourceId w).app _ z)) := by
    have h₀ : (arrowSourceFst w).app _ ((arrowSourceFst w ≫ arrowSourceId w).app _ z) =
        (arrowSourceFst w).app _ z := by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app
        ((Category.assoc (arrowSourceFst w) _ _).trans
          (congrArg (arrowSourceFst w ≫ ·) (arrowSourceId_fst w))) (op ⦋0⦌)) z
      exact this
    refine Eq.trans ?_ (congrArg _ h₀).symm
    rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hH,
      lift_fst_assoc, const_comp, σ_zero_eq_yonedaEquiv_const]
  let H₁ : Homotopy ((arrowSourceFst w ≫ arrowSourceId w) ≫ T) T :=
    .mk' (H.h ≫ T) (by rw [← Category.assoc, H.h₀]) (by rw [← Category.assoc, H.h₁,
      Category.id_comp])
  let H₂ : Homotopy ((arrowSourceFst w ≫ arrowSourceId w) ≫ T) T' :=
    .mk' (H.h ≫ T') (by rw [← Category.assoc, H.h₀, Category.assoc, Category.assoc, h])
      (by rw [← Category.assoc, H.h₁, Category.id_comp])
  refine Homotopy.exists_of_isCoCartesian_of_whiskerRight_eq (p := q) H₁ H₂ ?_ (fun z ↦ ?_)
    (fun z ↦ ?_) (arrowSourceMap i rfl) ?_
  · rw [Homotopy.mk'_h, Homotopy.mk'_h, Category.assoc, Category.assoc, hT.comp_eq, hT'.comp_eq]
  · refine (hT.isCoCartesian (H.component z) (hc z)).of_edge_eq ?_
    rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h,
      ← yonedaEquiv_comp, Category.assoc]
  · refine (hT'.isCoCartesian (H.component z) (hc z)).of_edge_eq ?_
    rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h,
      ← yonedaEquiv_comp, Category.assoc]
  · rw [Homotopy.mk'_h, Homotopy.mk'_h, ← Category.assoc, ← Category.assoc,
      whiskerRight_contraction_h, Category.assoc, Category.assoc, hi]

include hT hT' in
/-- **Relative uniqueness of pushforwards.** If `T` and `T'` agree on the identity arrows, then they
give equivalent functors to the weighted nerve of the strict model. The equivalence can be chosen
constant on a simplicial subset `W'` of `W` over which `T` and `T'` agree. -/
theorem exists_homotopy_functor_of_comp_eq [CoCartesianFibration q]
    (h : arrowSourceId w ≫ T = arrowSourceId w ≫ T') (i : W' ⟶ W) [Mono i]
    {w' : W' ⟶ nerve C} (hw : i ≫ w = w')
    (hi : arrowSourceMap i hw ≫ T = arrowSourceMap i hw ≫ T') :
    ∃ K : Homotopy hT.functor hT'.functor, K.h ≫ weightedNerve.π _ = fst _ _ ≫ w ∧
      (∀ x, (K.component x).IsEquivalence) ∧ i ▷ _ ≫ K.h = fst _ _ ≫ i ≫ hT.functor := by
  subst hw
  obtain ⟨L, hL, hLc, hLi⟩ := hT.exists_homotopy_pushforward hT' h i hi
  -- The values of the homotopy on edges with constant component in `Δ[1]`.
  have hL₀ {z z' : (arrowSource w) _⦋0⦌} (e : Edge z z')
      (he : (e.map (arrowSourceFst w)).edge = W.σ 0 ((arrowSourceFst w).app _ z))
      (j : (Δ[1] : SSet.{u}) _⦋0⦌) :
      ((e.tensor (Edge.id j)).map L.h).IsCoCartesian q := by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases j
    · refine (hT.isCoCartesian e he).of_edge_eq ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app L.h₀ (op ⦋1⦌)) e.edge).symm
    · refine (hT'.isCoCartesian e he).of_edge_eq ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app L.h₁ (op ⦋1⦌)) e.edge).symm
  let ε : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 1) := Edge.mk (yonedaEquiv (𝟙 Δ[1]))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
      yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
      yonedaEquiv_const])
  have hfst {n : SimplexCategoryᵒᵖ} (x : (arrowSource (fst W Δ[1] ≫ w)).obj n) :
      (arrowSourceFst w).app n ((arrowSourceMap (w' := fst W Δ[1] ≫ w) (fst W Δ[1]) rfl).app n x) =
        ((arrowSourceFst (fst W Δ[1] ≫ w)).app n x).1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (arrowSourceMap_fst (fst W Δ[1]) rfl) n) x
  have hP : IsArrowPushforward q (arrowCylinder w ≫ L.h) := by
    constructor
    · rw [Category.assoc, hL, hT.comp_eq, arrowCylinder, lift_fst_assoc, arrowSourceMap_snd_assoc]
    · intro z z' e he
      refine (hL₀ (e.map (arrowSourceMap (fst _ _) rfl)) ?_
        ((arrowSourceFst _).app _ z).2).of_edge_eq ?_
      · refine (hfst _).trans ((congrArg Prod.fst he).trans (congrArg (W.σ 0) (hfst z).symm))
      · refine congrArg (L.h.app (op ⦋1⦌)) (Prod.ext rfl ?_)
        exact (Edge.id_edge _).trans (congrArg Prod.snd he).symm
  let K : Homotopy hT.functor hT'.functor := .mk' hP.functor
    ((hP.comp_functor ι₀ (by rw [ι₀_fst_assoc])).trans (functor_congr _ _ (by
      rw [← Category.assoc, ι₀_arrowCylinder, L.h₀])))
    ((hP.comp_functor ι₁ (by rw [ι₁_fst_assoc])).trans (functor_congr _ _ (by
      rw [← Category.assoc, ι₁_arrowCylinder, L.h₁])))
  refine ⟨K, hP.functor_π, fun x ↦ ?_, ?_⟩
  swap
  · have h₁ : i ▷ Δ[1] ≫ fst W Δ[1] ≫ w = fst W' Δ[1] ≫ i ≫ w := by rw [whiskerRight_fst_assoc]
    rw [Homotopy.mk'_h, hP.comp_functor _ h₁, hT.comp_functor i rfl,
      (hT.arrowSourceMap_comp i rfl).comp_functor (fst W' Δ[1]) rfl]
    refine functor_congr _ _ ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ L.h) (whiskerRight_arrowCylinder i))).trans ?_
    rw [Category.assoc, hLi, arrowCylinder, lift_fst_assoc]
  refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _
    (weightedNerve.π (strictModel q))).2 ⟨?_, ?_⟩
  · refine (hP.isCoCartesian_map_functor ((Edge.id x).tensor ε) fun {z z'} e he ↦ ?_).of_edge_eq
      ?_
    · let e₁ := e.map (arrowSourceMap (fst _ _) rfl)
      have h₁ : (((Edge.id ((arrowSourceMap (fst W Δ[1]) rfl).app _ z)).tensor ε).map
          L.h).IsCoCartesian q :=
        ((hLc ((arrowSourceMap (fst W Δ[1]) rfl).app _ z)).isCoCartesian q).of_edge_eq (by
          rw [Homotopy.component_edge, yonedaEquiv_comp]
          exact congrArg (L.h.app _) (Prod.ext (const_app_one (W := Δ[1]) _ _) rfl))
      have h₂ := hL₀ e₁ ?_ (stdSimplex.obj₀Equiv.symm 1)
      · refine (h₁.of_compStruct h₂
          (((Edge.CompStruct.idComp e₁).tensor (Edge.CompStruct.compId ε)).map L.h)).of_edge_eq ?_
        exact congrArg (L.h.app (op ⦋1⦌)) (Prod.ext rfl (congrArg Prod.snd he).symm)
      · have hz : (arrowSourceFst _).app _ z = (x, stdSimplex.obj₀Equiv.symm 0) :=
          (e.map (arrowSourceFst _)).src_eq.symm.trans ((congrArg
            ((W ⊗ Δ[1] : SSet.{u}).δ 1) he).trans ((Edge.id x).tensor ε).src_eq)
        refine (hfst _).trans ((congrArg Prod.fst he).trans ((Edge.id_edge x).trans ?_))
        exact congrArg (W.σ 0) ((hfst z).trans (congrArg Prod.fst hz)).symm
    · rw [Edge.map_edge, Homotopy.component_edge, Homotopy.mk'_h, yonedaEquiv_comp]
      refine congrArg (hP.functor.app _) (Prod.ext ?_ rfl)
      exact (const_app_one (W := Δ[1]) x _).symm
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (w.app _ x))
    rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc,
      Homotopy.mk'_h, functor_π, lift_fst_assoc, const_comp, Edge.id_edge,
      σ_zero_eq_yonedaEquiv_const]

include hT hT' in
/-- **Uniqueness of pushforwards.** If `T` and `T'` agree on the identity arrows, then they give
equivalent functors to the weighted nerve of the strict model. -/
theorem exists_homotopy_functor [CoCartesianFibration q]
    (h : arrowSourceId w ≫ T = arrowSourceId w ≫ T') :
    ∃ K : Homotopy hT.functor hT'.functor, K.h ≫ weightedNerve.π _ = fst _ _ ≫ w ∧
      ∀ x, (K.component x).IsEquivalence := by
  obtain ⟨K, hK, hK', -⟩ := hT.exists_homotopy_functor_of_comp_eq hT' h (⊥ : W.Subcomplex).ι rfl
    (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun x ↦ (show False from ((arrowSourceFst _).app n x :
        ((⊥ : W.Subcomplex) : SSet).obj n).property).elim))
  exact ⟨K, hK, hK'⟩

end Homotopy

end IsArrowPushforward

end SSet

end
