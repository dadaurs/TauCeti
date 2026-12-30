/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice.ULift
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model

/-!
# Undercategories of small models

Let `f : X ⟶ Y` be a categorical equivalence whose source is the universe lift of a smaller
quasicategory `X`, and let `c` be an object of `X`. We show that the undercategory `Y_{f c/}` is
equivalent to the universe lift of the undercategory `X_{c/}`, compatibly with the projections.

## Main results

* `SSet.comma.exists_iso_uliftFunctor_cosliceModel`: undercategories of universe lifts.
* `SSet.comma.exists_isCategoricalEquivalence_cosliceModel`: the equivalence.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.9.3.
-/

public section

universe v u

open CategoryTheory Simplicial

namespace SSet

instance quasicategory_cosliceModel {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    Quasicategory (cosliceModel X x : SSet.{u}) :=
  quasicategory_of_innerFibration (cosliceModelπ X x)

namespace comma

variable {X : SSet.{u}} (b : (uliftFunctor.{v}.obj X) _⦋0⦌)

/-- The undercategory of an object of the universe lift of `X` is the universe lift of the
undercategory. -/
theorem exists_iso_uliftFunctor_cosliceModel :
    ∃ e : uliftFunctor.{v}.obj (cosliceModel X b.down : SSet.{u}) ≅
        comma (𝟙 (uliftFunctor.{v}.obj X)) b,
      e.hom ≫ π _ _ = uliftFunctor.{v}.map (cosliceModelπ X b.down) := by
  have h₁ (p : Δ[0] ⟶ X) (hp : p = yonedaEquiv.symm b.down) :
      ∃ e : coslice p ≅ (cosliceModel X b.down : SSet.{u}),
        e.hom ≫ cosliceModelπ X b.down = coslice.π p := by
    subst hp
    exact ⟨_, cosliceModelIso_hom_cosliceModelπ b.down⟩
  have h₂ (i : uliftFunctor.{v}.obj X ⟶ uliftFunctor.{v}.obj X) (b') (hi : i = 𝟙 _)
      (hb : b' = b) : ∃ e : comma i b' ≅ comma (𝟙 (uliftFunctor.{v}.obj X)) b,
        e.hom ≫ π _ _ = π i b' := by
    subst hi hb
    exact ⟨Iso.refl _, Category.id_comp _⟩
  obtain ⟨e₁, he₁⟩ := h₁ (const b.down) (yonedaEquiv.injective (by simp))
  obtain ⟨e₂, he₂⟩ := h₂ (uliftFunctor.{v}.map (𝟙 X)) (X.uliftFunctorObjEquiv.{v} _ b.down)
    (uliftFunctor.{v}.map_id X) (ULift.ext (uliftFunctorObjEquiv_down _ _ _))
  have : IsIso (toCoslice (𝟙 X) b.down) := (MorphismProperty.isomorphisms SSet.{u}).of_isPullback
    (isPullback (𝟙 X) b.down) (.infer_property _)
  have h₃ : π (𝟙 X) b.down = toCoslice (𝟙 X) b.down ≫ coslice.π _ :=
    (Category.comp_id _).symm.trans (isPullback (𝟙 X) b.down).w
  refine ⟨uliftFunctor.{v}.mapIso (e₁.symm ≪≫ (asIso (toCoslice (𝟙 X) b.down)).symm) ≪≫
    uliftIso (𝟙 X) b.down ≪≫ e₂, ?_⟩
  have h₄ : (uliftIso.{v} (𝟙 X) b.down).hom ≫ π _ _ = uliftFunctor.{v}.map (π (𝟙 X) b.down) :=
    uliftIso_hom_π
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, he₂, h₄, Functor.mapIso_hom,
    ← Functor.map_comp, h₃]
  refine congrArg _ ?_
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, he₁]
  exact IsIso.inv_hom_id_assoc _ _

/-- **Undercategories of small models.** A categorical equivalence from the universe lift of `X` to
`Y` induces an equivalence from the universe lift of the undercategory of `b` to the undercategory
of the image of `b`. -/
theorem exists_isCategoricalEquivalence_cosliceModel [X.Quasicategory] {Y : SSet.{max u v}}
    [Y.Quasicategory] (f : uliftFunctor.{v}.obj X ⟶ Y)
    (hf : QCat.IsCategoricalEquivalence (X := ⟨uliftFunctor.{v}.obj X, inferInstance⟩)
      (Y := ⟨Y, inferInstance⟩) (ObjectProperty.homMk f)) :
    ∃ W : uliftFunctor.{v}.obj (cosliceModel X b.down : SSet.{u}) ⟶ comma (𝟙 Y) (f.app _ b),
      W ≫ π _ _ = uliftFunctor.{v}.map (cosliceModelπ X b.down) ≫ f ∧
        QCat.IsCategoricalEquivalence
          (X := ⟨uliftFunctor.{v}.obj (cosliceModel X b.down : SSet.{u}), inferInstance⟩)
          (Y := ⟨comma (𝟙 Y) (f.app _ b), inferInstance⟩) (ObjectProperty.homMk W) := by
  obtain ⟨e, he⟩ := exists_iso_uliftFunctor_cosliceModel b
  refine ⟨e.hom ≫ mapUnder f b, by rw [Category.assoc, mapUnder_π, reassoc_of% he], ?_⟩
  let e' : (⟨uliftFunctor.{v}.obj (cosliceModel X b.down : SSet.{u}), inferInstance⟩ :
      QCat.{max u v}) ⟶ ⟨comma (𝟙 (uliftFunctor.{v}.obj X)) b, inferInstance⟩ :=
    ObjectProperty.homMk e.hom
  have : IsIso e' := ⟨ObjectProperty.homMk e.inv, ObjectProperty.hom_ext _ e.hom_inv_id,
    ObjectProperty.hom_ext _ e.inv_hom_id⟩
  exact (QCat.IsCategoricalEquivalence.of_isIso e').comp (isCategoricalEquivalence_mapUnder f _ hf)

end comma

end SSet

end
