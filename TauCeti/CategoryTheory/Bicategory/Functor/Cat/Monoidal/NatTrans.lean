/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# The coherence isomorphisms of a monoidal pseudofunctor

Let `F` be a pseudofunctor to `Cat` with monoidal categories `F.obj X` and strong monoidal functors
`F.map f`. The conditions of `CategoryTheory.Pseudofunctor.IsMonoidal` on the isomorphisms
`F.mapId X` and `F.mapComp f g` are equations between components. This file gives them in the form
of monoidal natural transformations `F.map (𝟙 X) ⟶ 𝟭 _` and
`F.map (f ≫ g) ⟶ F.map f ⋙ F.map g`.

If the source of `F` is locally discrete, that is, if `F` is a pseudofunctor on a category, then the
condition on `F.mapComp f g` implies the one on `F.mapId X`, and there is no condition on `F.map₂`.

## Main results

* `CategoryTheory.Pseudofunctor.isMonoidal_mapId_hom`,
  `CategoryTheory.Pseudofunctor.isMonoidal_mapComp_hom` and
  `CategoryTheory.Pseudofunctor.isMonoidal_mapComp'_hom`: the coherence isomorphisms of a monoidal
  pseudofunctor are monoidal natural transformations.
* `CategoryTheory.Pseudofunctor.IsMonoidal.of_isMonoidal_mapComp_hom`: a pseudofunctor on a category
  is monoidal if its composition isomorphisms are monoidal natural transformations.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

section Bicategory

variable {B : Type*} [Bicategory B] (F : B ⥤ᵖ Cat) [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : B} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]

/-- The unit isomorphisms of a monoidal pseudofunctor are monoidal natural transformations. -/
lemma isMonoidal_mapId_hom (X : B) :
    NatTrans.IsMonoidal (F₂ := 𝟭 (F.obj X)) (F.mapId X).hom.toNatTrans where
  unit := IsMonoidal.ε_comp_mapId_hom_app X
  tensor M N := (IsMonoidal.μ_comp_mapId_hom_app M N).trans (Category.comp_id _).symm

/-- The composition isomorphisms of a monoidal pseudofunctor are monoidal natural
transformations. -/
lemma isMonoidal_mapComp_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp f g).hom.toNatTrans where
  unit := IsMonoidal.ε_comp_mapComp_hom_app f g
  tensor M N := IsMonoidal.μ_comp_mapComp_hom_app f g M N

/-- The flexible composition isomorphisms `mapComp'` of a monoidal pseudofunctor are monoidal
natural transformations. -/
lemma isMonoidal_mapComp'_hom {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp' f g fg h).hom.toNatTrans where
  unit := ε_comp_mapComp'_hom_app f g fg h
  tensor M N := μ_comp_mapComp'_hom_app f g fg h M N

end Bicategory

namespace IsMonoidal

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat}
  [∀ X, MonoidalCategory (F.obj X)] [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]

/-- A pseudofunctor on a category, with monoidal categories as values and strong monoidal functors
`F.map f`, is monoidal if its composition isomorphisms are monoidal natural transformations. The
unit isomorphisms are then monoidal as well. -/
lemma of_isMonoidal_mapComp_hom
    (hComp : ∀ {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z), NatTrans.IsMonoidal
      (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor) (F.mapComp f g).hom.toNatTrans) :
    F.IsMonoidal := by
  have hComp' {X Y Z : LocallyDiscrete B} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
      NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
        (F.mapComp' f g fg h).hom.toNatTrans := by
    subst h
    rw [mapComp'_eq_mapComp]
    exact hComp f g
  -- `F.mapId X` at objects in the image of `F.map (𝟙 X)` is a case of `mapComp'`. The general case
  -- follows by naturality.
  have hε (X) : (F.mapId X).inv.toNatTrans.app (𝟙_ _) = ε (F.map (𝟙 X)).toFunctor := by
    have h := (hComp' (𝟙 X) (𝟙 X) (𝟙 X) (Category.comp_id _)).unit
    have h' := (F.mapId X).inv.toNatTrans.naturality (ε (F.map (𝟙 X)).toFunctor)
    rw [mapComp'_comp_id_hom_app] at h
    rw [← cancel_mono ((F.map (𝟙 X)).toFunctor.map (ε (F.map (𝟙 X)).toFunctor))]
    exact h'.symm.trans (h.trans (Functor.LaxMonoidal.comp_ε _ _))
  have hμ {X} (M N : F.obj X) : (F.mapId X).inv.toNatTrans.app (M ⊗ N) =
      ((F.mapId X).inv.toNatTrans.app M ⊗ₘ (F.mapId X).inv.toNatTrans.app N) ≫
        μ (F.map (𝟙 X)).toFunctor M N := by
    have h₁ : (F.mapId X).inv.toNatTrans.app
        ((F.map (𝟙 X)).toFunctor.obj M ⊗ (F.map (𝟙 X)).toFunctor.obj N) =
        ((F.mapId X).inv.toNatTrans.app _ ⊗ₘ (F.mapId X).inv.toNatTrans.app _) ≫
          μ (F.map (𝟙 X)).toFunctor _ _ := by
      have h := (hComp' (𝟙 X) (𝟙 X) (𝟙 X) (Category.comp_id _)).tensor M N
      have h' := (F.mapId X).inv.toNatTrans.naturality (μ (F.map (𝟙 X)).toFunctor M N)
      simp only [mapComp'_comp_id_hom_app] at h
      rw [← cancel_mono ((F.map (𝟙 X)).toFunctor.map (μ (F.map (𝟙 X)).toFunctor M N)),
        Category.assoc]
      exact h'.symm.trans (h.trans (congrArg (_ ≫ ·) (Functor.LaxMonoidal.comp_μ _ _ M N)))
    have h₂ := (F.mapId X).inv.toNatTrans.naturality
      ((F.mapId X).inv.toNatTrans.app M ⊗ₘ (F.mapId X).inv.toNatTrans.app N)
    have h₃ (P : F.obj X) :=
      (F.mapId X).inv.toNatTrans.naturality ((F.mapId X).inv.toNatTrans.app P)
    rw [← cancel_mono ((F.map (𝟙 X)).toFunctor.map
      ((F.mapId X).inv.toNatTrans.app M ⊗ₘ (F.mapId X).inv.toNatTrans.app N))]
    simp only [Cat.Hom.id_toFunctor, Functor.id_obj, Functor.id_map] at h₂ h₃
    simp [← h₂, h₁, ← μ_natural, h₃]
  refine .of_natTrans (fun X ↦ ⟨?_, fun M N ↦ ?_⟩) hComp
  · simp [← hε]
  · rw [← cancel_mono ((F.mapId X).inv.toNatTrans.app (M ⊗ N)), Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, hμ]
    simp

end IsMonoidal

end CategoryTheory.Pseudofunctor
