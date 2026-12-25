module
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Sites.Big.Module

import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Sections
public section
open CategoryTheory 
universe u

namespace AlgebraicGeometry.Scheme.Modules
theorem ext' {S X X' : Scheme.{u}}
    (F : S.Modules) {h : X ⟶ S} {h' : X' ⟶ S} (b : X' ⟶ X) (w : b ≫ h = h') (U : X.Opens)
    (U' : X'.Opens) (hU : U' ≤ b ⁻¹ᵁ U) {n : ℕ} (m : Fin n → Γ((pullback h).obj F, U)) :
    bigSectionsRestrictLE ((exteriorPower n).obj F) b w U U' hU
        ((F.pullbackExteriorPowerIso h n).inv.app U
          (((pullback h).obj F).exteriorPowerSections U n (ModuleCat.exteriorPower.mk m))) =
      (F.pullbackExteriorPowerIso h' n).inv.app U'
        (((pullback h').obj F).exteriorPowerSections U' n (ModuleCat.exteriorPower.mk fun k ↦
          bigSectionsRestrictLE F b w U U' hU (m k))) := by
  subst w
  have key : (F.pullbackExteriorPowerIso (b ≫ h) n).hom ≫
      (exteriorPower n).map ((pullbackComp b h).inv.app F) =
        (pullbackComp b h).inv.app ((exteriorPower n).obj F) ≫
          (pullback b).map (F.pullbackExteriorPowerIso h n).hom ≫
            (((pullback h).obj F).pullbackExteriorPowerIso b n).hom := by
    rw [pullbackExteriorPowerIso_hom, pullbackExteriorPowerIso_hom, pullbackExteriorPowerIso_hom]
    exact TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp b h n F
  let z := ((pullback h).obj F).exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)
  let y := (F.pullbackExteriorPowerIso h n).inv.app U z
  -- `key` on the restriction of `m₁ ∧ ⋯ ∧ mₙ`: both sides are the wedge of the `b^* mₖ`.
  have h₀ := (congrArg (((pullback b).map (F.pullbackExteriorPowerIso h n).hom).app U')
    (pullbackComp_inv_app_bigSectionsRestrictLE _ h b U U' hU y)).trans
      ((b.pullbackSectionsLE_naturality _ U U' hU _ y).trans
        (congrArg _ ((F.pullbackExteriorPowerIso h n).modules_inv_hom_id_app_apply U z)))
  have h₂ := pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk ((pullback h).obj F) b U U'
    hU m
  rw [← pullbackExteriorPowerIso_hom] at h₂
  have h₄ := (exteriorPower_map_app_exteriorPowerSections_mk _ ((pullbackComp b h).inv.app F) U'
    fun k ↦ bigSectionsRestrictLE F b rfl U U' hU (m k)).trans
      (congrArg (fun v ↦ (((pullback b).obj ((pullback h).obj F)).exteriorPowerSections U' n)
        (ModuleCat.exteriorPower.mk v))
        (funext fun k ↦ pullbackComp_inv_app_bigSectionsRestrictLE F h b U U' hU (m k)))
  rw [← (F.pullbackExteriorPowerIso (b ≫ h) n).modules_hom_inv_id_app_apply U'
    (bigSectionsRestrictLE _ _ _ _ _ _ _)]
  refine congrArg _ ((ConcreteCategory.bijective_of_isIso
    (((exteriorPower n).map ((pullbackComp b h).inv.app F)).app U')).injective ?_)
  exact (congr($(key).app U' _)).trans (((congrArg _ h₀).trans h₂).trans h₄.symm)
