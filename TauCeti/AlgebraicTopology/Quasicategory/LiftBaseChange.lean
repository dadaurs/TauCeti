/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
public import TauCeti.AlgebraicTopology.Quasicategory.LiftCategory
public import TauCeti.CategoryTheory.Comma.AgreeUpToTarget

/-!
# Base change of lifts

Let `X' ⟶ S'` be the pullback of `p : X ⟶ S` along `b : S' ⟶ S`. Lifts of `r : K ⟶ S` to `X`
restrict to lifts of `r' : K' ⟶ S'` to `X'`, for each map `i : K' ⟶ K` over `b`. We define this as a
functor between the homotopy categories of lifts, and we show that it commutes with composition with
maps over the base. The example is the restriction of sections of the unstraightening of a diagram
along a functor of the index categories.

## Main definitions

* `SSet.LiftCategory.baseChange`: the functor.

## Main results

* `SSet.LiftCategory.arrow_push_baseChange`: the compatibility with maps over the base.
* `SSet.LiftCategory.arrow_precomp_baseChange`: the compatibility with restriction.

## References

* J. Lurie, *Higher Topos Theory*, §2.4.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.LiftCategory

variable {X S X' S' K K' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
  (sq : IsPullback t p' p b) {r : K ⟶ S} {r' : K' ⟶ S'} (i : K' ⟶ K) (h : i ≫ r = r' ≫ b)

/-- Base change of lifts, on simplicial sets of lifts. -/
noncomputable def baseChangeMap : (ihomOver p r : SSet) ⟶ ihomOver p' r' :=
  ihomOver.homEquiv.symm ⟨sq.lift (i ▷ _ ≫ (ihomOver.homEquiv (𝟙 (ihomOver p r : SSet))).val)
    (fst _ _ ≫ r') (by
      rw [Category.assoc, (ihomOver.homEquiv _).property, whiskerRight_fst_assoc, h,
        Category.assoc]), sq.lift_snd _ _ _⟩

lemma homEquiv_comp_baseChangeMap {Z : SSet.{u}} (φ : Z ⟶ ihomOver p r) :
    (ihomOver.homEquiv (φ ≫ baseChangeMap sq i h)).val ≫ t =
      i ▷ Z ≫ (ihomOver.homEquiv φ).val := by
  rw [ihomOver.homEquiv_comp_coe, baseChangeMap, Equiv.apply_symm_apply, Category.assoc,
    sq.lift_fst, whisker_exchange_assoc, ← ihomOver.homEquiv_comp_coe, Category.comp_id]

/-- **Base change of lifts.** -/
@[expose]
noncomputable def baseChange : LiftCategory p r ⥤ LiftCategory p' r' :=
  functorOfMap (baseChangeMap sq i h)
    (fun a ↦ ⟨sq.lift (i ≫ a.val) r' (by rw [Category.assoc, a.property, h]), sq.lift_snd _ _ _⟩)
    fun a ↦ by
      refine ihomOver.obj₀Equiv.injective (Subtype.ext (sq.hom_ext ?_ ?_))
      · rw [Equiv.apply_symm_apply, sq.lift_fst, ihomOver.obj₀Equiv_app_coe,
          ← Category.id_comp (baseChangeMap sq i h), Category.assoc, homEquiv_comp_baseChangeMap]
        have h' := ihomOver.obj₀Equiv_app_coe (𝟙 (ihomOver p r : SSet)) (ihomOver.obj₀Equiv.symm a)
        replace h' := (congrArg Subtype.val (ihomOver.obj₀Equiv.apply_symm_apply a)).symm.trans h'
        rw [h', ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      · rw [(ihomOver.obj₀Equiv _).property, (ihomOver.obj₀Equiv _).property]

@[reassoc]
lemma baseChange_obj_val_comp (a : LiftCategory p r) :
    ((baseChange sq i h).obj a).val ≫ t = i ≫ a.val := sq.lift_fst _ _ _

/-- The base change of a homotopy. -/
noncomputable def baseChangeHomotopy {a c : LiftCategory p r} (H : Homotopy a.val c.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) :
    Homotopy ((baseChange sq i h).obj a).val ((baseChange sq i h).obj c).val :=
  .mk' (sq.lift (i ▷ _ ≫ H.h) (fst _ _ ≫ r') (by
      rw [Category.assoc, hH, whiskerRight_fst_assoc, h, Category.assoc]))
    (sq.hom_ext (by rw [Category.assoc, sq.lift_fst, ι₀_comp_assoc, H.h₀, baseChange_obj_val_comp])
      (by rw [Category.assoc, sq.lift_snd, ι₀_fst_assoc, ((baseChange sq i h).obj a).property]))
    (sq.hom_ext (by rw [Category.assoc, sq.lift_fst, ι₁_comp_assoc, H.h₁, baseChange_obj_val_comp])
      (by rw [Category.assoc, sq.lift_snd, ι₁_fst_assoc, ((baseChange sq i h).obj c).property]))

@[reassoc]
lemma baseChangeHomotopy_h_comp {a c : LiftCategory p r} (H : Homotopy a.val c.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) :
    (baseChangeHomotopy sq i h H hH).h ≫ t = i ▷ _ ≫ H.h := by
  rw [baseChangeHomotopy, Homotopy.mk'_h, sq.lift_fst]

@[reassoc]
lemma baseChangeHomotopy_h_snd {a c : LiftCategory p r} (H : Homotopy a.val c.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) :
    (baseChangeHomotopy sq i h H hH).h ≫ p' = fst _ _ ≫ r' := by
  rw [baseChangeHomotopy, Homotopy.mk'_h, sq.lift_snd]

lemma baseChange_map_homClass {a c : LiftCategory p r} (H : Homotopy a.val c.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) : (baseChange sq i h).map (homClass H hH) =
      homClass (baseChangeHomotopy sq i h H hH) (baseChangeHomotopy_h_snd sq i h H hH) := by
  refine functorOfMap_map_homClass (baseChangeMap sq i h) _ _ H hH
    (baseChangeHomotopy sq i h H hH) _ (sq.hom_ext ?_ ?_)
  · rw [homEquiv_comp_baseChangeMap, Equiv.apply_symm_apply, baseChangeHomotopy_h_comp]
  · rw [(ihomOver.homEquiv _).property, baseChangeHomotopy_h_snd]

/-- The base change of a coCartesian lift is coCartesian. -/
lemma isCoCartesian_map_baseChange {a : LiftCategory p r} {x y : K' _⦋0⦌} (e : Edge x y)
    (he : ((e.map i).map a.val).IsCoCartesian p) :
    (e.map ((baseChange sq i h).obj a).val).IsCoCartesian p' := by
  have h' : ((e.map ((baseChange sq i h).obj a).val).map t).IsCoCartesian p :=
    he.of_edge_eq (congrArg (fun F ↦ F.app (op ⦋1⦌) e.edge) (baseChange_obj_val_comp sq i h a)).symm
  exact h'.of_isPullback sq

/-- Classes of homotopies with the same underlying map are equal. -/
lemma arrow_homClass_eq {a c a' c' : LiftCategory p r} (ha : a.val = a'.val) (hc : c.val = c'.val)
    {H : Homotopy a.val c.val} {H' : Homotopy a'.val c'.val} (hH : H.h ≫ p = fst _ _ ≫ r)
    (hH' : H'.h ≫ p = fst _ _ ≫ r) (w : H.h = H'.h) :
    Arrow.mk (homClass H hH) = Arrow.mk (homClass H' hH') := by
  obtain rfl : a = a' := Subtype.ext ha
  obtain rfl : c = c' := Subtype.ext hc
  exact congrArg Arrow.mk (homClass_congr w hH)

/-- **Base change is determined by its composite with the projection.** -/
lemma arrow_baseChange_map_homClass_eq {a c : LiftCategory p r} (H : Homotopy a.val c.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) {a' c' : LiftCategory p' r'} (H' : Homotopy a'.val c'.val)
    (hH' : H'.h ≫ p' = fst _ _ ≫ r') (ha : a'.val ≫ t = i ≫ a.val) (hc : c'.val ≫ t = i ≫ c.val)
    (w : H'.h ≫ t = i ▷ _ ≫ H.h) :
    Arrow.mk ((baseChange sq i h).map (homClass H hH)) = Arrow.mk (homClass H' hH') := by
  rw [baseChange_map_homClass]
  refine arrow_homClass_eq (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_) _ _ (sq.hom_ext ?_ ?_)
  · rw [baseChange_obj_val_comp, ha]
  · rw [((baseChange sq i h).obj a).property, a'.property]
  · rw [baseChange_obj_val_comp, hc]
  · rw [((baseChange sq i h).obj c).property, c'.property]
  · rw [baseChangeHomotopy_h_comp, w]
  · rw [baseChangeHomotopy_h_snd, hH']

variable [InnerFibration p]

/-- **Base change commutes with maps over the base.** -/
lemma arrow_push_baseChange {Y Y' : SSet.{u}} {s : Y' ⟶ Y} {q' : Y' ⟶ S'} {q : Y ⟶ S}
    (sq' : IsPullback s q' q b) (F : X ⟶ Y) (hF : F ≫ q = p) (F' : X' ⟶ Y')
    (hF' : F' ≫ q' = p') (w : F' ≫ s = t ≫ F) {a c : LiftCategory p r} (φ : a ⟶ c) :
    Arrow.mk ((baseChange sq' i h).map ((push F hF r).map φ)) =
      Arrow.mk ((push F' hF' r').map ((baseChange sq i h).map φ)) := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  have w' : (baseChangeHomotopy sq i h H hH).h ≫ F' ≫ s = i ▷ _ ≫ H.h ≫ F := by
    rw [w, baseChangeHomotopy_h_comp_assoc]
  have ho (a : LiftCategory p r) : (((baseChange sq i h).obj a).val ≫ F') ≫ s = i ≫ a.val ≫ F := by
    rw [Category.assoc, w, baseChange_obj_val_comp_assoc]
  rw [baseChange_map_homClass, push_map_homClass, push_map_homClass]
  exact arrow_baseChange_map_homClass_eq sq' i h (a := (push F hF r).obj a)
    (c := (push F hF r).obj c) (H.postcomp F) _ (a' := (push F' hF' r').obj _)
      (c' := (push F' hF' r').obj _) _ _ (ho a) (ho c)
        ((congrArg (· ≫ s) (Homotopy.postcomp_h _ F')).trans ((Category.assoc _ _ _).trans
          (w'.trans (congrArg (i ▷ _ ≫ ·) (Homotopy.postcomp_h H F)).symm)))

/-- **Base change commutes with restriction.** -/
lemma arrow_precomp_baseChange {J J' : SSet.{u}} (j : J ⟶ K) (j' : J' ⟶ K') (k : J' ⟶ J)
    (w : j' ≫ i = k ≫ j) {l : J ⟶ S} {l' : J' ⟶ S'} (hl : j ≫ r = l) (hl' : j' ≫ r' = l')
    {a c : LiftCategory p r} (φ : a ⟶ c) :
    Arrow.mk ((baseChange sq k (by rw [← hl, ← hl', Category.assoc, ← h, reassoc_of% w])).map
      ((precomp j p hl).map φ)) =
        Arrow.mk ((precomp j' p' hl').map ((baseChange sq i h).map φ)) := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  have ho (a : LiftCategory p r) : (j' ≫ ((baseChange sq i h).obj a).val) ≫ t = k ≫ j ≫ a.val := by
    rw [Category.assoc, baseChange_obj_val_comp, reassoc_of% w]
  have w' : (j' ▷ _ ≫ (baseChangeHomotopy sq i h H hH).h) ≫ t = k ▷ _ ≫ j ▷ _ ≫ H.h := by
    rw [Category.assoc, baseChangeHomotopy_h_comp, ← comp_whiskerRight_assoc, w,
      comp_whiskerRight_assoc]
  rw [baseChange_map_homClass, precomp_map_homClass, precomp_map_homClass]
  exact arrow_baseChange_map_homClass_eq sq k _ (a := (precomp j p hl).obj a)
    (c := (precomp j p hl).obj c) (H.precomp j) _ (a' := (precomp j' p' hl').obj _)
      (c' := (precomp j' p' hl').obj _) _ _ (ho a) (ho c)
        ((congrArg (· ≫ t) (Homotopy.precomp_h _ j')).trans
          (w'.trans (congrArg (k ▷ _ ≫ ·) (Homotopy.precomp_h H j)).symm))

end SSet.LiftCategory
