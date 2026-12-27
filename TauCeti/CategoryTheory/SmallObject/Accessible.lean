/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument
public import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits

/-!
# The small object argument preserves filtered colimits

Let `I` be a small class of morphisms between `κ`-presentable objects. The functorial
factorization given by the small object argument for `I` and `κ` preserves `κ`-filtered colimits.

## Main results

* `CategoryTheory.SmallObject.preservesColimitsOfShape_functor`: attaching cells along all
  commutative squares preserves `κ`-filtered colimits.
* `CategoryTheory.SmallObject.preservesColimitsOfShape_iteration`: so does the iteration of this
  construction.

## References

* J. Lurie, *Higher topos theory*, Proposition A.1.2.5 and Remark A.1.2.6.
-/

public section

universe w v u

namespace CategoryTheory.SmallObject

open Category Limits

variable {C : Type u} [Category.{v} C]

section Functor

variable {I : Type*} {A B : I → C} (f : ∀ i, A i ⟶ B i) [HasPushouts C]
  [∀ {X S : C} (πX : X ⟶ S), HasColimitsOfShape (Discrete (FunctorObjIndex f πX)) C]

/-- The cell attached along a commutative square. -/
private noncomputable def cell {π : Arrow C} (x : FunctorObjIndex f π.hom) :
    B x.i ⟶ functorObj f π.hom :=
  Sigma.ι (functorObjTgtFamily f π.hom) x ≫ ρFunctorObj f π.hom

/-- The image of a commutative square under a morphism of arrows. -/
private def mapIndex {π π' : Arrow C} (τ : π ⟶ π') (x : FunctorObjIndex f π.hom) :
    FunctorObjIndex f π'.hom :=
  ⟨x.i, x.t ≫ τ.left, x.b ≫ τ.right, by simp⟩

private lemma cell_congr {π : Arrow C} {i : I} {t t' : A i ⟶ π.left} {b b' : B i ⟶ π.right}
    (w : t ≫ π.hom = f i ≫ b) (w' : t' ≫ π.hom = f i ≫ b') (ht : t = t') (hb : b = b') :
    cell f ⟨i, t, b, w⟩ = cell f ⟨i, t', b', w'⟩ := by
  subst ht hb
  rfl

private lemma cell_functorMap {π π' : Arrow C} (τ : π ⟶ π') (x : FunctorObjIndex f π.hom) :
    cell f x ≫ functorMap f τ = cell f (mapIndex f τ x) := by
  obtain ⟨i, t, b, w⟩ := x
  simp [cell, mapIndex, functorMap, ι_functorMapTgt_assoc f τ i t b w _ rfl]

private lemma functorObj_hom_ext {π : Arrow C} {Z : C} {g h : functorObj f π.hom ⟶ Z}
    (h₁ : ιFunctorObj f π.hom ≫ g = ιFunctorObj f π.hom ≫ h)
    (h₂ : ∀ x, cell f x ≫ g = cell f x ≫ h) : g = h := by
  refine pushout.hom_ext h₁ (Sigma.hom_ext _ _ fun x ↦ ?_)
  simpa [cell] using h₂ x

variable (κ : Cardinal.{w}) [Fact κ.IsRegular] [∀ i, IsCardinalPresentable (A i) κ]
  [∀ i, IsCardinalPresentable (B i) κ] {K : Type*} [Category* K] [EssentiallySmall.{w} K]
  [IsCardinalFiltered K κ]

section

variable {F : K ⥤ Arrow C} {c : Cocone F} (hl : IsColimit (Arrow.leftFunc.mapCocone c))
  (hr : IsColimit (Arrow.rightFunc.mapCocone c))

include κ hl hr in
omit [HasPushouts C]
  [∀ {X S : C} (πX : X ⟶ S), HasColimitsOfShape (Discrete (FunctorObjIndex f πX)) C] in
private lemma exists_index (x : FunctorObjIndex f c.pt.hom) :
    ∃ (k : K) (t : A x.i ⟶ (F.obj k).left) (b : B x.i ⟶ (F.obj k).right)
      (_ : t ≫ (F.obj k).hom = f x.i ≫ b),
      t ≫ (c.ι.app k).left = x.t ∧ b ≫ (c.ι.app k).right = x.b := by
  obtain ⟨k, t', b', ht, hb, sq⟩ := IsCardinalPresentable.exists_commSq_of_isColimit κ
    (Functor.whiskerLeft F Arrow.leftToRight) hl hr c.pt.hom
    (fun k ↦ (c.ι.app k).w) (t := f x.i) (l := x.t) (r := x.b) ⟨x.w.symm⟩
  exact ⟨k, t', b', sq.w.symm, ht, hb⟩

include κ hl hr in
private lemma cell_comp_eq (s : Cocone (F ⋙ functor f ⋙ Arrow.leftFunc)) {k k' : K} {i : I}
    {t : A i ⟶ (F.obj k).left} {b : B i ⟶ (F.obj k).right} (w : t ≫ (F.obj k).hom = f i ≫ b)
    {t' : A i ⟶ (F.obj k').left} {b' : B i ⟶ (F.obj k').right}
    (w' : t' ≫ (F.obj k').hom = f i ≫ b')
    (ht : t ≫ (c.ι.app k).left = t' ≫ (c.ι.app k').left)
    (hb : b ≫ (c.ι.app k).right = b' ≫ (c.ι.app k').right) :
    cell f ⟨i, t, b, w⟩ ≫ s.ι.app k = cell f ⟨i, t', b', w'⟩ ≫ s.ι.app k' := by
  have := isFiltered_of_isCardinalFiltered K κ
  obtain ⟨l, a, a', h₁⟩ := IsCardinalPresentable.exists_eq_of_isColimit κ hl t t' ht
  have h₃ {k₀ : K} (α : k₀ ⟶ l) : (F.map α).right ≫ (c.ι.app l).right = (c.ι.app k₀).right :=
    congrArg (·.right) (c.w α)
  obtain ⟨l', d, h₂⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hr
    (b ≫ (F.map a).right) (b' ≫ (F.map a').right)
      ((assoc _ _ _).trans ((congrArg (b ≫ ·) (h₃ a)).trans (hb.trans
        ((congrArg (b' ≫ ·) (h₃ a')).symm.trans (assoc _ _ _).symm))))
  have hs {k k' : K} (a : k ⟶ k') : functorMap f (F.map a) ≫ s.ι.app k' = s.ι.app k := s.w a
  have h₁' : t ≫ (F.map a).left = t' ≫ (F.map a').left := h₁
  have h₂' : (b ≫ (F.map a).right) ≫ (F.map d).right =
    (b' ≫ (F.map a').right) ≫ (F.map d).right := h₂
  have h' : cell f (mapIndex f (F.map (a ≫ d)) ⟨i, t, b, w⟩) =
      cell f (mapIndex f (F.map (a' ≫ d)) ⟨i, t', b', w'⟩) :=
    cell_congr f _ _ (by simp [reassoc_of% h₁']) (by simpa using h₂')
  rw [← hs (a ≫ d), ← hs (a' ≫ d)]
  refine (assoc _ _ _).symm.trans (Eq.trans ?_ (assoc _ _ _))
  exact congrArg (· ≫ s.ι.app l') ((cell_functorMap f _ ⟨i, t, b, w⟩).trans
    (h'.trans (cell_functorMap f _ ⟨i, t', b', w'⟩).symm))

/-- Attaching cells commutes with `κ`-filtered colimits. -/
private noncomputable def isColimitFunctorLeft :
    IsColimit ((functor f ⋙ Arrow.leftFunc).mapCocone c) := by
  choose k t b w ht hb using exists_index f κ hl hr
  have hs (s : Cocone (F ⋙ functor f ⋙ Arrow.leftFunc)) {k k' : K} (a : k ⟶ k') :
      functorMap f (F.map a) ≫ s.ι.app k' = s.ι.app k := s.w a
  let s' (s : Cocone (F ⋙ functor f ⋙ Arrow.leftFunc)) : Cocone (F ⋙ Arrow.leftFunc) :=
    { pt := s.pt
      ι.app k := ιFunctorObj f (F.obj k).hom ≫ s.ι.app k
      ι.naturality k k' a := by
        refine Eq.trans ?_ (comp_id _).symm
        refine (ιFunctorObj_naturality_assoc f (F.map a) (s.ι.app k')).symm.trans ?_
        rw [hs] }
  let g (s : Cocone (F ⋙ functor f ⋙ Arrow.leftFunc)) : c.pt.left ⟶ s.pt := hl.desc (s' s)
  have hg (s) (k) : (c.ι.app k).left ≫ g s = ιFunctorObj f (F.obj k).hom ≫ s.ι.app k :=
    hl.fac (s' s) k
  let d (s : Cocone (F ⋙ functor f ⋙ Arrow.leftFunc)) : functorObj f c.pt.hom ⟶ s.pt :=
    pushout.desc (g s) (Sigma.desc fun x ↦ cell f ⟨x.i, t x, b x, w x⟩ ≫ s.ι.app (k x)) (by
      refine Sigma.hom_ext _ _ fun x ↦ ?_
      have h : f x.i ≫ cell f ⟨x.i, t x, b x, w x⟩ = t x ≫ ιFunctorObj f (F.obj (k x)).hom :=
        FunctorObjIndex.comm f _ ⟨x.i, t x, b x, w x⟩
      have h' : Sigma.ι (functorObjSrcFamily f c.pt.hom) x ≫ functorObjLeft f c.pt.hom =
        f x.i ≫ Sigma.ι (functorObjTgtFamily f c.pt.hom) x := by simp
      rw [Sigma.ι_comp_desc_assoc, reassoc_of% h', Sigma.ι_comp_desc, ← ht x, assoc, hg]
      exact (assoc _ _ _).symm.trans ((congrArg (· ≫ s.ι.app (k x)) h.symm).trans (assoc _ _ _)))
  have hd₁ (s) : ιFunctorObj f c.pt.hom ≫ d s = g s := pushout.inl_desc _ _ _
  have hd₂ (s) (x) : cell f x ≫ d s = cell f ⟨x.i, t x, b x, w x⟩ ≫ s.ι.app (k x) := by
    simp [d, cell]
  refine IsColimit.mk (fun s ↦ d s) (fun s j ↦ functorObj_hom_ext f ?_ fun x ↦ ?_) fun s m hm ↦
    functorObj_hom_ext f ?_ fun x ↦ ?_
  · refine (ιFunctorObj_naturality_assoc f (c.ι.app j) (d s)).trans ?_
    rw [hd₁, hg]
  · refine (assoc _ _ _).symm.trans ((congrArg (· ≫ d s) (cell_functorMap f _ _)).trans ?_)
    exact (hd₂ s _).trans (cell_comp_eq f κ hl hr s _ x.w (ht _) (hb _))
  · rw [hd₁]
    refine hl.hom_ext fun j ↦ Eq.trans ?_ (hg s j).symm
    refine (ιFunctorObj_naturality_assoc f (c.ι.app j) m).symm.trans ?_
    exact congrArg (_ ≫ ·) (hm j)
  · refine Eq.trans ?_ ((congrArg (_ ≫ ·) (hm _)).trans (hd₂ s x).symm)
    refine Eq.trans ?_ (assoc _ _ _)
    refine congrArg (· ≫ m) (Eq.trans ?_ (cell_functorMap f (c.ι.app (k x))
      ⟨x.i, t x, b x, w x⟩).symm)
    exact cell_congr f x.w _ (ht x).symm (hb x).symm

end

include κ in
/-- Attaching cells between `κ`-presentable objects along all commutative squares preserves
`κ`-filtered colimits. -/
theorem preservesColimitsOfShape_functor [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (functor f) where
  preservesColimit {F} := by
    refine preservesColimit_of_preserves_colimit_cocone
      (Comma.coconeOfPreservesIsColimit F (colimit.isColimit _) (colimit.isColimit _)) ?_
    exact Comma.fstSndJointlyReflectColimit
      (isColimitFunctorLeft f κ (colimit.isColimit _) (colimit.isColimit _)) (colimit.isColimit _)

end Functor

section Iteration

variable (I : MorphismProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [I.IsCardinalForSmallObjectArgument κ] (K : Type*) [Category* K] [EssentiallySmall.{w} K]
  [IsCardinalFiltered K κ] [HasColimitsOfShape K C]

/-- **The small object argument preserves `κ`-filtered colimits.** The functorial factorization
given by the small object argument for a class of morphisms between `κ`-presentable objects
preserves `κ`-filtered colimits. -/
theorem preservesColimitsOfShape_iteration
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ) :
    PreservesColimitsOfShape K (iteration I κ) := by
  have := hasColimitsOfShape_discrete I κ
  have := hasPushouts I κ
  have := hasIterationOfShape I κ
  have (i : I.toSet) := (hI i.val.hom i.property).1
  have (i : I.toSet) := (hI i.val.hom i.property).2
  have hf := preservesColimitsOfShape_functor I.homFamily κ (K := K)
  let P : ObjectProperty (Arrow C ⥤ Arrow C) := ObjectProperty.preservesColimitsOfShape K
  let Φ := succStruct I κ
  let G := Φ.iterationFunctor κ.ord.ToType
  have hP {J : Type _} [Category J] {F : J ⥤ Arrow C ⥤ Arrow C} [HasColimitsOfShape J C]
      {c : Cocone F} (hc : IsColimit c) (h : ∀ j, P (F.obj j)) : P c.pt := by
    have : HasColimitsOfShape J (Arrow C) := inferInstanceAs (HasColimitsOfShape J (Comma _ _))
    exact P.prop_of_isColimit hc h
  have hJ (j : κ.ord.ToType) : P (G.obj j) := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      obtain rfl := hj.eq_bot
      exact P.prop_of_iso (Φ.iterationFunctorObjBotIso _).symm
        (inferInstanceAs (PreservesColimitsOfShape K (𝟭 (Arrow C))))
    | succ j hj hj' =>
      have : PreservesColimitsOfShape K (G.obj j) := hj'
      exact P.prop_of_iso (Φ.iterationFunctorObjSuccIso j hj).symm
        (inferInstanceAs (PreservesColimitsOfShape K (G.obj j ⋙ functor I.homFamily)))
    | isSuccLimit j hj hj' =>
      have := hasColimitsOfShape_of_isSuccLimit C j hj
      exact hP (G.isColimitOfIsWellOrderContinuous j hj) fun i ↦ hj' i.val i.property
  exact hP (Φ.isColimitIterationCocone κ.ord.ToType) hJ

end Iteration

end CategoryTheory.SmallObject
