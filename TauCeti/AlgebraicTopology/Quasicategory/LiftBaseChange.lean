/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LiftCategory

/-!
# Base change of lifts

Let `X' ⟶ S'` be the pullback of `p : X ⟶ S` along `b : S' ⟶ S`. Lifts of `r : K ⟶ S` to `X`
restrict to lifts of `r' : K' ⟶ S'` to `X'`, for each map `i : K' ⟶ K` over `b`. We define this as a
functor between the homotopy categories of lifts, and we show that it commutes with composition with
maps over the base. The example is the restriction of sections of the unstraightening of a diagram
along a functor of the index categories.

## Main definitions

* `SSet.LiftCategory.baseChange`: the functor.
* `SSet.LiftCategory.baseChangePush`: the compatibility with maps over the base.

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

variable {Y Y' : SSet.{u}} {s : Y' ⟶ Y} {q' : Y' ⟶ S'} {q : Y ⟶ S} (sq' : IsPullback s q' q b)

/-- **Base change commutes with maps over the base.** -/
noncomputable def baseChangePush [InnerFibration p] (F : X ⟶ Y) (hF : F ≫ q = p) (F' : X' ⟶ Y')
    (hF' : F' ≫ q' = p') (w : F' ≫ s = t ≫ F) :
    baseChange sq i h ⋙ push F' hF' r' ≅ push F hF r ⋙ baseChange sq' i h :=
  have ho (a : LiftCategory p r) : (push F' hF' r').obj ((baseChange sq i h).obj a) =
      (baseChange sq' i h).obj ((push F hF r).obj a) := by
    refine Subtype.ext (sq'.hom_ext ?_ ?_)
    · rw [baseChange_obj_val_comp, push_obj_val, push_obj_val, Category.assoc, w,
        baseChange_obj_val_comp_assoc]
    · exact ((push F' hF' r').obj _).property.trans ((baseChange sq' i h).obj _).property.symm
  NatIso.ofComponents (fun a ↦ eqToIso (ho a)) fun {a c} φ ↦ by
    obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
    have h₁ := (congrArg (push F' hF' r').map (baseChange_map_homClass sq i h H hH)).trans
      (push_map_homClass F' hF' _ (baseChangeHomotopy_h_snd sq i h H hH))
    have h₂ := (congrArg (baseChange sq' i h).map (push_map_homClass F hF H hH)).trans
      (baseChange_map_homClass sq' i h (a := (push F hF r).obj a) (c := (push F hF r).obj c)
        (H.postcomp F) _)
    refine (congrArg (· ≫ _) (h₁.trans (homClass_eq_eqToHom_comp (ho a) (ho c).symm
      (H' := baseChangeHomotopy sq' i h (a := (push F hF r).obj a) (c := (push F hF r).obj c)
        (H.postcomp F) (by rw [Homotopy.postcomp_h, Category.assoc, hF, hH]))
      (sq'.hom_ext ?_ ?_) _))).trans ?_
    · refine ((congrArg (· ≫ s) (Homotopy.postcomp_h _ F')).trans ?_).trans
        ((congrArg (i ▷ _ ≫ ·) (Homotopy.postcomp_h H F)).symm.trans
          (baseChangeHomotopy_h_comp sq' i h (a := (push F hF r).obj a)
            (c := (push F hF r).obj c) (H.postcomp F) _).symm)
      rw [Category.assoc, w, baseChangeHomotopy_h_comp_assoc]
    · refine ((congrArg (· ≫ q') (Homotopy.postcomp_h _ F')).trans ?_).trans
        (baseChangeHomotopy_h_snd sq' i h (a := (push F hF r).obj a)
          (c := (push F hF r).obj c) (H.postcomp F) _).symm
      rw [Category.assoc, hF', baseChangeHomotopy_h_snd]
    · refine .trans ?_ (congrArg (eqToHom (ho a) ≫ ·) h₂).symm
      simp

end SSet.LiftCategory
