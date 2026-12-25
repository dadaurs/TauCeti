import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Sections
import TauCeti.AlgebraicGeometry.Sites.Big.ExteriorPower
import TauCeti.AlgebraicGeometry.Sites.Big.Tensor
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
  have hr (G : S.Modules) (s : Γ((pullback h).obj G, U)) : bigSectionsRestrictLE G b rfl U U' hU s =
      ((pullbackComp b h).hom.app G).app U' (b.pullbackSectionsLE _ U U' hU s) := by
    rw [← pullbackComp_inv_app_bigSectionsRestrictLE G h b U U' hU s]
    exact (((pullbackComp b h).app G).modules_inv_hom_id_app_apply U' _).symm
  -- `key` in inverse form
  have key : (exteriorPower n).map ((pullbackComp b h).inv.app F) ≫
      (((pullback h).obj F).pullbackExteriorPowerIso b n).inv ≫
        (pullback b).map (F.pullbackExteriorPowerIso h n).inv =
      (F.pullbackExteriorPowerIso (b ≫ h) n).inv ≫
          (pullbackComp b h).inv.app ((exteriorPower n).obj F) := by
    have := TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp b h n F
    simp only [← pullbackExteriorPowerIso_hom] at this
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    sorry
  sorry

/-- products are preserved by monoidal transformations -/
theorem gen {S X : Scheme.{u}} {P Q : S.Modules ⥤ X.Modules} [P.LaxMonoidal] [Q.LaxMonoidal]
    (τ : P ⟶ Q) [τ.IsMonoidal] (F G : S.Modules) (U : X.Opens) (s : Γ(P.obj F, U))
    (t : Γ(P.obj G, U)) :
    (τ.app (MonoidalCategoryStruct.tensorObj F G)).app U ((Functor.LaxMonoidal.μ P F G).app U (tmulRight _ t s)) =
      (Functor.LaxMonoidal.μ Q F G).app U (tmulRight _ ((τ.app G).app U t) ((τ.app F).app U s)) := by
  have h := NatTrans.IsMonoidal.tensor (τ := τ) F G
  rw [MonoidalCategory.tensorHom_def] at h
  rw [← whiskerLeft_app_tmulRight, ← whiskerRight_app_tmulRight]
  exact congr($(h).app U _)
end AlgebraicGeometry.Scheme.Modules
#check @AlgebraicGeometry.Scheme.Modules.pullbackComp_inv_app_bigSectionsRestrictLE
section
open TauCeti AlgebraicGeometry
attribute [simp] AlgebraicGeometry.Scheme.Modules.appAt_pointModuleFunctor_μ_tmul TauCeti.appAt_pointModuleFunctor_ε
end
