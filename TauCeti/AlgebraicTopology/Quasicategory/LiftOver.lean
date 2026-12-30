/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LiftBaseChange

/-!
# Composition of lifts with maps over a map of bases

Let `t : X' ⟶ X` be a map over a map `b : S' ⟶ S` of simplicial sets. Composition with `t` sends
lifts of `r : K ⟶ S'` to `X'` to lifts of the composite of `r` and `b` to `X`. We define this as a
functor on the homotopy categories of lifts, and show that it undoes base change.

## Main definitions

* `SSet.LiftCategory.over`: the functor.

## Main results

* `SSet.LiftCategory.arrow_precomp_over_eq`: restriction of a composite is a composite with a base
  change.

## References

* J. Lurie, *Higher Topos Theory*, §2.4.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.LiftCategory

variable {X S X' S' K K' : SSet.{u}} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
  (t : X' ⟶ X) (w : t ≫ p = p' ≫ b) {r : K ⟶ S'} {r₁ : K ⟶ S} (hr : r ≫ b = r₁)

/-- Composition of lifts with a map over a map of bases, on simplicial sets of lifts. -/
noncomputable def overMap : (ihomOver p' r : SSet) ⟶ ihomOver p r₁ :=
  ihomOver.homEquiv.symm ⟨(ihomOver.homEquiv (𝟙 (ihomOver p' r : SSet))).val ≫ t, by
    rw [Category.assoc, w, ← Category.assoc, (ihomOver.homEquiv _).property, Category.assoc, hr]⟩

lemma homEquiv_comp_overMap {Z : SSet.{u}} (φ : Z ⟶ ihomOver p' r) :
    (ihomOver.homEquiv (φ ≫ overMap t w hr)).val = (ihomOver.homEquiv φ).val ≫ t := by
  rw [ihomOver.homEquiv_comp_coe, overMap, Equiv.apply_symm_apply, ← Category.assoc,
    ← ihomOver.homEquiv_comp_coe, Category.comp_id]

/-- **Composition of lifts with a map over a map of bases.** -/
@[expose]
noncomputable def over : LiftCategory p' r ⥤ LiftCategory p r₁ :=
  functorOfMap (overMap t w hr)
    (fun a ↦ ⟨a.val ≫ t, by rw [Category.assoc, w, ← Category.assoc, a.property, hr]⟩)
    fun a ↦ by
      refine ihomOver.obj₀Equiv.injective (Subtype.ext ?_)
      rw [Equiv.apply_symm_apply, ihomOver.obj₀Equiv_app_coe,
        ← Category.id_comp (overMap t w hr), homEquiv_comp_overMap, ← Category.assoc,
        ← ihomOver.obj₀Equiv_app_coe]
      exact congrArg (·.val ≫ t) (ihomOver.obj₀Equiv.apply_symm_apply a)

@[simp]
lemma over_obj_val (a : LiftCategory p' r) : ((over t w hr).obj a).val = a.val ≫ t := (rfl)

lemma over_map_homClass {a c : LiftCategory p' r} (H : Homotopy a.val c.val)
    (hH : H.h ≫ p' = fst _ _ ≫ r) : (over t w hr).map (homClass H hH) =
      homClass (a := (over t w hr).obj a) (b := (over t w hr).obj c) (H.postcomp t) (by
        rw [Homotopy.postcomp_h, Category.assoc, w, ← Category.assoc, hH, Category.assoc, hr]) := by
  refine functorOfMap_map_homClass (overMap t w hr) (fun a : LiftCategory p' r ↦
    (⟨a.val ≫ t, by rw [Category.assoc, w, ← Category.assoc, a.property, hr]⟩ :
      LiftCategory p r₁)) _ H hH (H.postcomp t) _ ?_
  rw [homEquiv_comp_overMap, Equiv.apply_symm_apply, Homotopy.postcomp_h]

/-- **Restriction of a composite.** Let `X''` be the base change of `X'` along a map `j` of bases.
If the composite of `X'' ⟶ X'` with `t` is `F`, then restriction after composition with `t` is base
change followed by composition with `F`. -/
lemma arrow_precomp_over_eq [InnerFibration p'] {X'' S'' : SSet.{u}} {s : X'' ⟶ X'}
    {p'' : X'' ⟶ S''} {j : S'' ⟶ S'} (sq : IsPullback s p'' p' j) (i : K' ⟶ K) {r' : K' ⟶ S''}
    (h : i ≫ r = r' ≫ j) {b' : S'' ⟶ S} (F : X'' ⟶ X) (wF : F ≫ p = p'' ≫ b') (hF : s ≫ t = F)
    {r₂ : K' ⟶ S} (hr' : r' ≫ b' = r₂) (hi : i ≫ r₁ = r₂) {a c : LiftCategory p' r} (φ : a ⟶ c) :
    Arrow.mk ((precomp i p hi).map ((over t w hr).map φ)) =
      Arrow.mk ((over F wF hr').map ((baseChange sq i h).map φ)) := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  subst hF
  have ho (a : LiftCategory p' r) : ((baseChange sq i h).obj a).val ≫ s ≫ t = i ≫ a.val ≫ t :=
    baseChange_obj_val_comp_assoc sq i h a t
  rw [baseChange_map_homClass, over_map_homClass, over_map_homClass]
  refine (congrArg Arrow.mk (precomp_map_homClass (a := (over t w hr).obj a)
    (b := (over t w hr).obj c) i hi (H.postcomp t) _)).trans
      (arrow_homClass_eq (ho a).symm (ho c).symm _ _ ?_)
  rw [Homotopy.postcomp_h, baseChangeHomotopy_h_comp_assoc]
  exact (Homotopy.precomp_h (H.postcomp t) i).trans (congrArg (i ▷ _ ≫ ·) (Homotopy.postcomp_h H t))

end SSet.LiftCategory

end
