/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Core

/-!
# The core of a monoidal pseudofunctor

Let `F : LocallyDiscrete B ⥤ᵖ Cat` be a monoidal pseudofunctor (`Pseudofunctor.IsMonoidal`). Its
fibrewise core `F.core`, with the groupoids `Core (F.obj X)` as values, is a monoidal pseudofunctor
for the tensor products and the comparisons of `F`. Its values are braided or symmetric and its
functors are braided if those of `F` are.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type*} [Category* B] (F : LocallyDiscrete B ⥤ᵖ Cat) [∀ X, MonoidalCategory (F.obj X)]

/-- The values of `F.core` are the cores of the values of `F`, with their tensor product. -/
instance monoidalCategoryCoreObj (X : LocallyDiscrete B) : MonoidalCategory (F.core.obj X) :=
  inferInstanceAs (MonoidalCategory (Core (F.obj X)))

/-- The values of `F.core` are braided if those of `F` are. -/
instance braidedCategoryCoreObj [∀ X, BraidedCategory (F.obj X)] (X : LocallyDiscrete B) :
    BraidedCategory (F.core.obj X) :=
  inferInstanceAs (BraidedCategory (Core (F.obj X)))

/-- The values of `F.core` are symmetric if those of `F` are. -/
instance symmetricCategoryCoreObj [∀ X, SymmetricCategory (F.obj X)] (X : LocallyDiscrete B) :
    SymmetricCategory (F.core.obj X) :=
  inferInstanceAs (SymmetricCategory (Core (F.obj X)))

/-- The functors of `F.core` are the cores of the functors of `F`, with their tensor
comparisons. -/
instance monoidalCoreMap [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]
    {X Y : LocallyDiscrete B} (f : X ⟶ Y) : (F.core.map f).toFunctor.Monoidal :=
  inferInstanceAs (F.map f).toFunctor.core.Monoidal

/-- The functors of `F.core` are braided if those of `F` are. -/
instance braidedCoreMap [∀ X, BraidedCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Braided] {X Y : LocallyDiscrete B} (f : X ⟶ Y) :
    (F.core.map f).toFunctor.Braided :=
  inferInstanceAs (F.map f).toFunctor.core.Braided

/-- The core of a monoidal pseudofunctor is monoidal. -/
instance isMonoidal_core [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal] :
    F.core.IsMonoidal where
  isMonoidal_mapComp_hom f g := by
    have h := IsMonoidal.isMonoidal_mapComp_hom (F := F) f g
    refine ⟨Core.hom_ext ?_, fun M N ↦ Core.hom_ext ?_⟩
    · exact (congrArg (_ ≫ ·) (F.core_mapComp_hom_app_iso_hom f g (𝟙_ _))).trans h.unit
    · exact (congrArg (_ ≫ ·) (F.core_mapComp_hom_app_iso_hom f g (M ⊗ N))).trans
        ((h.tensor M.of N.of).trans (congrArg₂ (fun φ ψ ↦ (φ ⊗ₘ ψ) ≫ _)
          (F.core_mapComp_hom_app_iso_hom f g M) (F.core_mapComp_hom_app_iso_hom f g N)).symm)

end CategoryTheory.Pseudofunctor
