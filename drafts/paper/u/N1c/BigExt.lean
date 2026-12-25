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
of `X` have a wedge product `m₁ ∧ ⋯ ∧ mₙ`, a section of `⋀ⁿ h^* F ≅ h^* (⋀ⁿ F)`. This file shows that
the wedge products commute with the restriction maps along morphisms of `S`-schemes, so that they
are a map of presheaves on the big site from the `n`-th exterior power of the module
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
  have hc : (pullbackComp b h).hom.app ((exteriorPower n).obj F) ≫
      (F.pullbackExteriorPowerIso (b ≫ h) n).hom =
        (pullback b).map (F.pullbackExteriorPowerIso h n).hom ≫
          (((pullback h).obj F).pullbackExteriorPowerIso b n).hom ≫
            (exteriorPower n).map ((pullbackComp b h).hom.app F) := by
    have key : (F.pullbackExteriorPowerIso (b ≫ h) n).hom ≫
        (exteriorPower n).map ((pullbackComp b h).inv.app F) =
          (pullbackComp b h).inv.app ((exteriorPower n).obj F) ≫
            (pullback b).map (F.pullbackExteriorPowerIso h n).hom ≫
              (((pullback h).obj F).pullbackExteriorPowerIso b n).hom := by
      rw [pullbackExteriorPowerIso_hom, pullbackExteriorPowerIso_hom, pullbackExteriorPowerIso_hom]
      exact TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp b h n F
    rw [← cancel_epi ((pullbackComp b h).inv.app _), Iso.inv_hom_id_app_assoc, ← reassoc_of% key,
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  have hr (G : S.Modules) (s : Γ((pullback h).obj G, U)) : bigSectionsRestrictLE G b rfl U U' hU s =
      ((pullbackComp b h).hom.app G).app U' (b.pullbackSectionsLE _ U U' hU s) := by
    rw [bigSectionsRestrictLE_apply, pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
      Category.comp_id]
  rw [← (F.pullbackExteriorPowerIso (b ≫ h) n).modules_hom_inv_id_app_apply U'
    (bigSectionsRestrictLE _ _ _ _ _ _ _), hr]
  simp_rw [hr]
  refine congrArg _ ?_
  -- Apply the comparison for `h` to `b^* (m₁ ∧ ⋯ ∧ mₙ)`, then the comparison for `b`.
  let z := ((pullback h).obj F).exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)
  have h₁ : ((pullback b).map (F.pullbackExteriorPowerIso h n).hom).app U'
      (b.pullbackSectionsLE _ U U' hU ((F.pullbackExteriorPowerIso h n).inv.app U z)) =
        b.pullbackSectionsLE _ U U' hU z :=
    (b.pullbackSectionsLE_naturality _ U U' hU _ _).trans
      (congrArg _ ((F.pullbackExteriorPowerIso h n).modules_inv_hom_id_app_apply U z))
  have h₂ := pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk ((pullback h).obj F) b U U'
    hU m
  rw [← pullbackExteriorPowerIso_hom] at h₂
  refine (congr($(hc).app U' (b.pullbackSectionsLE _ U U' hU
    ((F.pullbackExteriorPowerIso h n).inv.app U z)))).trans ?_
  refine (congrArg (fun t ↦ ((exteriorPower n).map ((pullbackComp b h).hom.app F)).app U'
    ((((pullback h).obj F).pullbackExteriorPowerIso b n).hom.app U' t)) h₁).trans ?_
  exact (congrArg _ h₂).trans (exteriorPower_map_app_exteriorPowerSections_mk _
    ((pullbackComp b h).hom.app F) U' _)

end AlgebraicGeometry.Scheme.Modules
