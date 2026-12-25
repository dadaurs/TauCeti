/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import Batteries.Linter
import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Pullback

/-!
# Pullback of exterior powers of modules on functors of perfect rings

Let `η : F ⟶ G` be a map of functors of perfect rings and `M` a module on `G`
(`TauCeti.PointModule`). The value of a pullback at `x` is the value at `η x`, and exterior powers
are formed value by value. So the pullback of `⋀ⁿ M` along `η` is `⋀ⁿ` of the pullback of `M`.

## Main declarations

* `TauCeti.PointModule.pullbackExteriorPowerIso`: the isomorphism `η^* ⋀ⁿ M ≅ ⋀ⁿ η^* M`.
* `TauCeti.PointModule.appAt_pullbackExteriorPowerIso_hom_mk`,
  `TauCeti.PointModule.appAt_pullbackExteriorPowerIso_inv_mk`: it is the identity on wedges.
-/

section

open CategoryTheory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} (η : F ⟶ G) (M : PointModule G) (n : ℕ)

/-- Pullback of modules along a map of functors commutes with exterior powers. -/
noncomputable def pullbackExteriorPowerIso :
    (pullback η).obj ((PresheafOfModulesOfCommRing.exteriorPower n).obj M) ≅
      (PresheafOfModulesOfCommRing.exteriorPower n).obj ((pullback η).obj M) :=
  (asIso ((PresheafOfModules.pushforwardExteriorPowerComparison
    (F := (NatTrans.mapElements η).op) (S := pointRing F) (R := pointRing G) (𝟙 _) n).app M)).symm

variable {A : PerfAlg.{u} p} (x : F.obj A) (a : Fin n → M.value (η.app A x))

/-- The inverse of `TauCeti.PointModule.pullbackExteriorPowerIso` is the identity on wedges. -/
@[simp]
theorem appAt_pullbackExteriorPowerIso_inv_mk :
    appAt (pullbackExteriorPowerIso η M n).inv x
        (ModuleCat.exteriorPower.mk (M := ((pullback η).obj M).value x) a) =
      ModuleCat.exteriorPower.mk (M := M.value (η.app A x)) a :=
  PresheafOfModules.pushforwardExteriorPowerComparison_app_app_mk
    (F := (NatTrans.mapElements η).op) (S := pointRing F) (R := pointRing G) (𝟙 _) n M
    (.op (.op (F.elementsMk A x))) a

/-- The isomorphism `TauCeti.PointModule.pullbackExteriorPowerIso` is the identity on wedges. -/
@[simp]
theorem appAt_pullbackExteriorPowerIso_hom_mk :
    appAt (pullbackExteriorPowerIso η M n).hom x
        (ModuleCat.exteriorPower.mk (M := M.value (η.app A x)) a) =
      ModuleCat.exteriorPower.mk (M := ((pullback η).obj M).value x) a := by
  refine (bijective_appAt_hom (pullbackExteriorPowerIso η M n).symm x).injective ?_
  refine Eq.trans ?_ (appAt_pullbackExteriorPowerIso_inv_mk η M n x a).symm
  exact congr(appAt $((pullbackExteriorPowerIso η M n).hom_inv_id) x _)

end TauCeti.PointModule

#lint-
