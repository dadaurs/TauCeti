/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal pseudofunctors on a category

Let `F : LocallyDiscrete B ⥤ᵖ Cat` be a pseudofunctor on a category `B` whose values `F.obj X` are
monoidal categories and whose functors `F.map f` are strong monoidal. This file introduces the
condition `Pseudofunctor.IsMonoidal F` that the composition isomorphisms
`F.map (f ≫ g) ≅ F.map f ⋙ F.map g` are monoidal natural transformations. If `B = Cᵒᵖ`, the functors
`F.map f` are pullback functors, and the condition says that pullback is compatible with tensor
products, coherently in composites.

The monoidal structures are ordinary instances on the categories `F.obj X` and the functors
`F.map f`, and `Pseudofunctor.IsMonoidal F` is a proposition about them. The structures already
present on a concrete pseudofunctor are used as they are, and braided or symmetric versions are
obtained by asking for stronger instances. The unit isomorphisms `F.map (𝟙 X) ≅ 𝟭 _` need no
condition: they are monoidal by `Pseudofunctor.isMonoidal_mapId_hom`. There is no condition on
`F.map₂` either, since the 2-morphisms of `LocallyDiscrete B` are identities.

The condition is made explicit in terms of the unit and tensor comparisons of the functors
`F.map f`, for the flexible composition isomorphisms `Pseudofunctor.mapComp'`: see
`Pseudofunctor.mapComp'_hom_app_tensorUnit`, `Pseudofunctor.mapComp'_hom_app_tensorObj` and their
versions `Pseudofunctor.map_ε_comp_mapComp'_inv_app`, `Pseudofunctor.map_μ_comp_mapComp'_inv_app`
for the inverse.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type*} [Category* B] (F : LocallyDiscrete B ⥤ᵖ Cat)
  [∀ X, MonoidalCategory (F.obj X)] [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]

/-- A pseudofunctor `F` from a category to `Cat`, with monoidal categories as values and strong
monoidal functors `F.map f`, is monoidal if its composition isomorphisms are monoidal natural
transformations. The unit isomorphisms are then monoidal as well, see
`CategoryTheory.Pseudofunctor.isMonoidal_mapId_hom`. -/
class IsMonoidal : Prop where
  /-- The composition isomorphisms are monoidal natural transformations. -/
  isMonoidal_mapComp_hom {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp f g).hom.toNatTrans

variable [F.IsMonoidal]

section MapComp

variable {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)

/-- The flexible composition isomorphisms `mapComp'` of a monoidal pseudofunctor are monoidal. -/
lemma isMonoidal_mapComp'_hom :
    NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp' f g fg h).hom.toNatTrans := by
  subst h
  rw [mapComp'_eq_mapComp]
  exact IsMonoidal.isMonoidal_mapComp_hom f g

/-- The composition isomorphism at the unit object, in terms of the unit comparisons. -/
@[reassoc]
lemma mapComp'_hom_app_tensorUnit :
    (F.mapComp' f g fg h).hom.toNatTrans.app (𝟙_ _) =
      η (F.map fg).toFunctor ≫ ε (F.map g).toFunctor ≫
        (F.map g).toFunctor.map (ε (F.map f).toFunctor) := by
  have := F.isMonoidal_mapComp'_hom f g fg h
  have := NatTrans.IsMonoidal.unit (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
    (τ := (F.mapComp' f g fg h).hom.toNatTrans)
  rw [← cancel_epi (ε (F.map fg).toFunctor)]
  simp

/-- The composition isomorphism at a tensor product, in terms of its values at the factors and the
tensor comparisons. -/
@[reassoc]
lemma mapComp'_hom_app_tensorObj (M N : F.obj X) :
    (F.mapComp' f g fg h).hom.toNatTrans.app (M ⊗ N) =
      δ (F.map fg).toFunctor M N ≫
        ((F.mapComp' f g fg h).hom.toNatTrans.app M ⊗ₘ
          (F.mapComp' f g fg h).hom.toNatTrans.app N) ≫
        μ (F.map g).toFunctor _ _ ≫ (F.map g).toFunctor.map (μ (F.map f).toFunctor M N) := by
  have := F.isMonoidal_mapComp'_hom f g fg h
  have := NatTrans.IsMonoidal.tensor (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
    (τ := (F.mapComp' f g fg h).hom.toNatTrans) M N
  rw [← cancel_epi (μ (F.map fg).toFunctor M N)]
  simp

/-- The inverse of the composition isomorphism is compatible with the unit comparisons. -/
@[reassoc]
lemma map_ε_comp_mapComp'_inv_app :
    (F.map g).toFunctor.map (ε (F.map f).toFunctor) ≫
        (F.mapComp' f g fg h).inv.toNatTrans.app (𝟙_ _) =
      η (F.map g).toFunctor ≫ ε (F.map fg).toFunctor := by
  rw [← cancel_mono ((F.mapComp' f g fg h).hom.toNatTrans.app (𝟙_ _)), Category.assoc,
    Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, mapComp'_hom_app_tensorUnit]
  simp

/-- The inverse of the composition isomorphism is compatible with the tensor comparisons. -/
@[reassoc]
lemma map_μ_comp_mapComp'_inv_app (M N : F.obj X) :
    (F.map g).toFunctor.map (μ (F.map f).toFunctor M N) ≫
        (F.mapComp' f g fg h).inv.toNatTrans.app (M ⊗ N) =
      δ (F.map g).toFunctor _ _ ≫
        ((F.mapComp' f g fg h).inv.toNatTrans.app M ⊗ₘ
          (F.mapComp' f g fg h).inv.toNatTrans.app N) ≫
        μ (F.map fg).toFunctor M N := by
  rw [← cancel_mono ((F.mapComp' f g fg h).hom.toNatTrans.app (M ⊗ N)), Category.assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app, mapComp'_hom_app_tensorObj]
  simp

end MapComp

section MapId

variable (X : LocallyDiscrete B)

/-- The unit isomorphism at the unit object is the unit comparison of `F.map (𝟙 X)`. -/
lemma mapId_inv_app_tensorUnit :
    (F.mapId X).inv.toNatTrans.app (𝟙_ _) = ε (F.map (𝟙 X)).toFunctor := by
  have h := F.mapComp'_hom_app_tensorUnit (𝟙 X) (𝟙 X) (𝟙 X) (Category.comp_id _)
  have h' := (F.mapId X).inv.toNatTrans.naturality (ε (F.map (𝟙 X)).toFunctor)
  rw [mapComp'_comp_id_hom_app] at h
  rw [← cancel_mono ((F.map (𝟙 X)).toFunctor.map (ε (F.map (𝟙 X)).toFunctor))]
  simpa [h] using h'.symm

/-- The unit isomorphism at a tensor product, in terms of its values at the factors and the tensor
comparison of `F.map (𝟙 X)`. -/
lemma mapId_inv_app_tensorObj (M N : F.obj X) :
    (F.mapId X).inv.toNatTrans.app (M ⊗ N) =
      ((F.mapId X).inv.toNatTrans.app M ⊗ₘ (F.mapId X).inv.toNatTrans.app N) ≫
        μ (F.map (𝟙 X)).toFunctor M N := by
  -- First for objects in the image of `F.map (𝟙 X)`, where `mapId` is a case of `mapComp'`.
  have h₁ : (F.mapId X).inv.toNatTrans.app
      ((F.map (𝟙 X)).toFunctor.obj M ⊗ (F.map (𝟙 X)).toFunctor.obj N) =
      ((F.mapId X).inv.toNatTrans.app _ ⊗ₘ (F.mapId X).inv.toNatTrans.app _) ≫
        μ (F.map (𝟙 X)).toFunctor _ _ := by
    have h := F.mapComp'_hom_app_tensorObj (𝟙 X) (𝟙 X) (𝟙 X) (Category.comp_id _) M N
    have h' := (F.mapId X).inv.toNatTrans.naturality (μ (F.map (𝟙 X)).toFunctor M N)
    simp only [mapComp'_comp_id_hom_app] at h
    rw [← cancel_mono ((F.map (𝟙 X)).toFunctor.map (μ (F.map (𝟙 X)).toFunctor M N))]
    simpa [h] using h'.symm
  -- The general case follows by naturality.
  have h₂ := (F.mapId X).inv.toNatTrans.naturality
    ((F.mapId X).inv.toNatTrans.app M ⊗ₘ (F.mapId X).inv.toNatTrans.app N)
  have h₃ (P : F.obj X) := (F.mapId X).inv.toNatTrans.naturality ((F.mapId X).inv.toNatTrans.app P)
  rw [← cancel_mono ((F.map (𝟙 X)).toFunctor.map
    ((F.mapId X).inv.toNatTrans.app M ⊗ₘ (F.mapId X).inv.toNatTrans.app N))]
  simp only [Cat.Hom.id_toFunctor, Functor.id_obj, Functor.id_map] at h₂ h₃
  simp [← h₂, h₁, ← μ_natural, h₃]

/-- The unit isomorphisms of a monoidal pseudofunctor are monoidal natural transformations. -/
lemma isMonoidal_mapId_hom :
    NatTrans.IsMonoidal (F₂ := 𝟭 _) (F.mapId X).hom.toNatTrans where
  unit := by simp [← mapId_inv_app_tensorUnit]
  tensor M N := by
    rw [← cancel_mono ((F.mapId X).inv.toNatTrans.app (M ⊗ N)), Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, mapId_inv_app_tensorObj]
    simp

end MapId

end CategoryTheory.Pseudofunctor
