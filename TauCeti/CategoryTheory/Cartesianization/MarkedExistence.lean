/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Marking
public import TauCeti.CategoryTheory.Cartesianization.Strict
import TauCeti.CategoryTheory.Cartesianization.Exact
import TauCeti.CategoryTheory.Cartesianization.Iso
import TauCeti.CategoryTheory.Functor.StrictExtension
import TauCeti.CategoryTheory.MorphismProperty.Representable.Cancellation

/-!
# Cartesianizations of marked grids

A grid whose vertical arrows lie in a class `E` has a cartesianization as soon as
pullbacks along the morphisms of `E` exist. We form the cartesianization in presheaves.
The map from its value at an upper set `U` to the value of the grid at `(⊤, j)`, where `j`
is the least second coordinate in `U`, is relatively representable, so each value is
representable.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.27.
-/

open CategoryTheory Limits

universe u v v' w w'

namespace CategoryTheory.Cartesianization

open Shape

private lemma IsCartesianization.of_comp {P : Type u} [PartialOrder P] [OrderTop P]
    {C : Type v} [Category.{w} C] {D : Type v'} [Category.{w'} D] {G : Shape P ⥤ C} (T : C ⥤ D)
    [T.Full] [T.Faithful] (h : IsCartesianization (G ⋙ T)) : IsCartesianization G := by
  intro U
  refine isLimitAt_iff.mpr fun X a ha ↦ ?_
  obtain ⟨l, hl, hu⟩ := isLimitAt_iff.mp (h U) (T.obj X) (fun x hx ↦ T.map (a x hx))
    (fun x y hx hy hxy ↦ (T.map_comp _ _).symm.trans (congrArg T.map (ha x y hx hy hxy)))
  obtain ⟨l, rfl⟩ := T.map_surjective l
  refine ⟨l, fun x hx ↦ T.map_injective ((T.map_comp _ _).trans (hl x hx)), fun l' hl' ↦ ?_⟩
  exact T.map_injective (hu _ fun x hx ↦ (T.map_comp _ _).symm.trans (congrArg T.map (hl' x hx)))

-- Regard the product of the two chains as a preorder category.
attribute [-instance] CategoryTheory.uniformProd CategoryTheory.prod'

variable {P : Type u} {R : Type u} [LinearOrder P] [OrderTop P] [Finite P] [LinearOrder R]
  [OrderTop R] [Finite R] {C : Type v} [Category.{w} C]

/-- A grid whose vertical arrows lie in a class admitting pullbacks and satisfying the usual
cancellation property has a cartesianization restricting to it. -/
public theorem exists_isCartesianization_of_vertical (E : MorphismProperty C) [E.HasPullbacks]
    [E.IsStableUnderBaseChange] [E.ContainsIdentities]
    (hcancel : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E p → (E (q ≫ p) ↔ E q))
    (F : P × R ⥤ C) (hF : ∀ ⦃x y : P × R⦄ (hxy : x ≤ y), x.2 = y.2 → E (F.map (homOfLE hxy))) :
    ∃ G : Shape (P × R) ⥤ C, IsCartesianization G ∧ inclusion (P × R) ⋙ G = F := by
  have : E.IsMultiplicative := { comp_mem q p hq hp := (hcancel q p hp).mpr hq }
  obtain ⟨G, hG, e⟩ := exists_isCartesianization (F ⋙ yoneda)
  have hmap {x y : P × R} (hxy : x ≤ y) (h : x.2 = y.2) :
      E.presheaf (G.map (homOfLE ((principal _).monotone hxy))) := by
    change E.presheaf ((inclusion _ ⋙ G).map (homOfLE hxy))
    rw [e]
    exact MorphismProperty.relative_map_of_hasPullbacks (hF hxy h)
  have : (E.presheaf).IsStableUnderBaseChange := E.relative_isStableUnderBaseChange
  have hU (U : Shape (P × R)) : yoneda.essImage (G.obj U) := by
    have hle : U ≤ principal _ (⊤, (π _ U).2) :=
      le_principal_iff.mpr (top_mem_iff_π_snd_le.mpr le_rfl)
    have h := hG.isExact.vertical E.presheaf
      (fun _ _ _ ↦ MorphismProperty.relative_cancel hcancel) (fun _ _ ↦ hmap) hle
      (by rw [π_principal])
    let i := eqToHom (Functor.congr_obj e (⊤, (π _ U).2)).symm
    have : IsIso (h.rep.fst i) := (h.rep.isPullback i).isIso_fst_of_isIso
    exact ⟨_, ⟨asIso (h.rep.fst i)⟩⟩
  let H : Shape (P × R) ⥤ C := Functor.essImage.liftFunctor G yoneda hU
  let i : H ⋙ yoneda ≅ G := Functor.essImage.liftFunctorCompIso G yoneda hU
  have hj : Function.Injective (inclusion (P × R)).obj := (principal (P × R)).injective
  obtain ⟨H', u, h⟩ := Functor.exists_strictExtension hj
    (Functor.fullyFaithfulCancelRight yoneda
      (Functor.isoWhiskerLeft (inclusion _) i ≪≫ eqToIso e) : inclusion _ ⋙ H ≅ F)
  exact ⟨H', ((hG.of_iso i.symm).of_comp yoneda).of_iso u, h⟩

end CategoryTheory.Cartesianization
