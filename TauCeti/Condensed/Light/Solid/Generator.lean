/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Projective

import TauCeti.CategoryTheory.Generator.GeneratorCogenerator
import TauCeti.CategoryTheory.Presentable.ProjectiveColimits
import TauCeti.Condensed.Light.Solid.Separator

/-!
# The compact projective generator of light solid modules

Let `R` be a quotient of `ℤ`, for instance the lifted integers. The light solid `R`-modules form a
reflective subcategory of the light condensed `R`-modules, and the countable product `∏_ℕ R` of
discrete copies of `R` is a compact projective generator of it
(`TauCeti.isLightSolid_reflective_and_generator`). See Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1).

Here compactness holds for the filtered index categories in the universe `u + 1` of the morphisms
between light condensed modules (`TauCeti.isFinitelyPresentable_lightSolidPi_succ`). For index
categories in the universe `u` this is `TauCeti.isFinitelyPresentable_lightSolidPi`, and the larger
ones are handled by `CategoryTheory.isFinitelyPresentable_of_projective`.
-/

public section

universe u

open CategoryTheory Limits LightCondensed

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- For a quotient `R` of `ℤ`, the homomorphisms out of the light solid module `∏_ℕ R` preserve the
filtered colimits indexed by categories in the universe `u + 1` of the morphisms. -/
theorem isFinitelyPresentable_lightSolidPi_succ (hR : Function.Surjective (Int.cast : ℤ → R)) :
    IsFinitelyPresentable.{u + 1} (lightSolidPi R) :=
  have := projective_lightSolidPi hR
  have := isFinitelyPresentable_lightSolidPi hR
  isFinitelyPresentable_of_projective.{u, u + 1, u + 1, u + 1} _

/-- **The compact projective generator of light solid modules.** Let `R` be a quotient of `ℤ`. The
inclusion of the light solid modules has a left adjoint, and the countable product of discrete
copies of `R` is light solid and is a projective, finitely presentable separator of the light solid
modules. -/
theorem isLightSolid_reflective_and_generator (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (IsLightSolid (R := R)).ι.IsRightAdjoint ∧
      ∃ h : IsLightSolid (∏ᶜ fun _ : ℕ ↦
          (LightCondensed.discrete (ModuleCat R)).obj (ModuleCat.of R R)),
        Projective (⟨_, h⟩ : (IsLightSolid (R := R)).FullSubcategory) ∧
        IsFinitelyPresentable.{u + 1} (⟨_, h⟩ : (IsLightSolid (R := R)).FullSubcategory) ∧
        IsSeparator (⟨_, h⟩ : (IsLightSolid (R := R)).FullSubcategory) := by
  let e := Pi.mapIso (fun _ : ℕ ↦
    (LightCondMod.LocallyConstant.functorIsoDiscrete R).app (ModuleCat.of R R))
  have h := (IsLightSolid (R := R)).prop_of_iso e (lightSolidPi R).property
  let e' : lightSolidPi R ≅ (⟨_, h⟩ : (IsLightSolid (R := R)).FullSubcategory) :=
    ObjectProperty.isoMk _ e
  have := isFinitelyPresentable_lightSolidPi_succ hR
  exact ⟨inferInstance, h, .of_iso e' (projective_lightSolidPi hR),
    isCardinalPresentable_of_iso e' _, IsSeparator.of_iso (isSeparator_lightSolidPi hR) e'⟩

end TauCeti
