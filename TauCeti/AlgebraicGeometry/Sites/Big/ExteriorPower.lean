/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Sites.Big.Module

import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Sections

/-!
# Wedges of sections on the big site

Let `F` be an `𝒪_S`-module. For an `S`-scheme `(X, h)`, sections `m₁, …, mₙ` of `h^* F` over an open
of `X` have a wedge product `m₁ ∧ ⋯ ∧ mₙ`, a section of `⋀ⁿ h^* F ≅ h^* (⋀ⁿ F)`. This file shows
that the wedge products commute with the restriction maps along morphisms of `S`-schemes, so that
they are a map of presheaves on the big site from the `n`-th exterior power of the module
`F^a : (X, h) ↦ Γ(X, h^* F)` to `(⋀ⁿ F)^a`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.bigSectionsRestrictLE_pullbackExteriorPowerIso_inv_app_mk`:
  wedge products of sections commute with the restriction maps of the big site.

## References

* [The Stacks Project, Section 35.8](https://stacks.math.columbia.edu/tag/03DR), for the module
  `F^a` on the big site.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The restriction maps of the big site along a morphism `b` of `S`-schemes carry the wedge product
of sections `mₖ` of `h^* F`, as a section of `h^* (⋀ⁿ F)`, to the wedge product of the restrictions
of the `mₖ`. -/
theorem bigSectionsRestrictLE_pullbackExteriorPowerIso_inv_app_mk {S X X' : Scheme.{u}}
    (F : S.Modules) {h : X ⟶ S} {h' : X' ⟶ S} (b : X' ⟶ X) (w : b ≫ h = h') (U : X.Opens)
    (U' : X'.Opens) (hU : U' ≤ b ⁻¹ᵁ U) {n : ℕ} (m : Fin n → Γ((pullback h).obj F, U)) :
    bigSectionsRestrictLE ((exteriorPower n).obj F) b w U U' hU
        ((F.pullbackExteriorPowerIso h n).inv.app U
          (((pullback h).obj F).exteriorPowerSections U n (ModuleCat.exteriorPower.mk m))) =
      (F.pullbackExteriorPowerIso h' n).inv.app U'
        (((pullback h').obj F).exteriorPowerSections U' n (ModuleCat.exteriorPower.mk fun k ↦
          bigSectionsRestrictLE F b w U U' hU (m k))) := by
  subst w
  -- The comparison for `b ≫ h`, in terms of those for `h` and for `b`.
  have key : (F.pullbackExteriorPowerIso (b ≫ h) n).hom ≫
      (exteriorPower n).map ((pullbackComp b h).inv.app F) =
        (pullbackComp b h).inv.app ((exteriorPower n).obj F) ≫
          (pullback b).map (F.pullbackExteriorPowerIso h n).hom ≫
            (((pullback h).obj F).pullbackExteriorPowerIso b n).hom := by
    rw [pullbackExteriorPowerIso_hom, pullbackExteriorPowerIso_hom, pullbackExteriorPowerIso_hom]
    exact TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp b h n F
  let z := ((pullback h).obj F).exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)
  let y := (F.pullbackExteriorPowerIso h n).inv.app U z
  -- Evaluate both sides of `key` at the restriction of `y`. On the right-hand side, the comparison
  -- for `h` gives `b^* (m₁ ∧ ⋯ ∧ mₙ)`, and the comparison for `b` gives the wedge of the `b^* mₖ`.
  have hz := (congrArg (((pullback b).map (F.pullbackExteriorPowerIso h n).hom).app U')
    (pullbackComp_inv_app_bigSectionsRestrictLE _ h b U U' hU y)).trans
      ((b.pullbackSectionsLE_naturality _ U U' hU _ y).trans
        (congrArg _ ((F.pullbackExteriorPowerIso h n).modules_inv_hom_id_app_apply U z)))
  have hb := pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk ((pullback h).obj F) b U U'
    hU m
  rw [← pullbackExteriorPowerIso_hom] at hb
  -- The wedge of the restrictions of the `mₖ` is also carried to the wedge of the `b^* mₖ`.
  have hm := (exteriorPower_map_app_exteriorPowerSections_mk _ ((pullbackComp b h).inv.app F) U'
    fun k ↦ bigSectionsRestrictLE F b rfl U U' hU (m k)).trans
      (congrArg (fun v ↦ (((pullback b).obj ((pullback h).obj F)).exteriorPowerSections U' n)
        (ModuleCat.exteriorPower.mk v))
        (funext fun k ↦ pullbackComp_inv_app_bigSectionsRestrictLE F h b U U' hU (m k)))
  rw [← (F.pullbackExteriorPowerIso (b ≫ h) n).modules_hom_inv_id_app_apply U'
    (bigSectionsRestrictLE _ _ _ _ _ _ _)]
  refine congrArg _ ((ConcreteCategory.bijective_of_isIso
    (((exteriorPower n).map ((pullbackComp b h).inv.app F)).app U')).injective ?_)
  exact (congr($(key).app U' _)).trans (((congrArg _ hz).trans hb).trans hm.symm)

end AlgebraicGeometry.Scheme.Modules
