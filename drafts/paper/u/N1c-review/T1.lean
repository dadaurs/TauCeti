import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
open CategoryTheory MonoidalCategory TauCeti
open Functor.LaxMonoidal
universe u v₁ v₂ u₁ u₂
section
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
example (X : C) {m n : ℕ} (h : m = n) :
    eqToHom (congrArg (tensorPow (F.obj X)) h) ≫ F.tensorPowComparison X n =
      F.tensorPowComparison X m ≫ F.map (eqToHom (congrArg (tensorPow X) h)) := by
  rw [eqToHom_map]; exact (eqToHom_naturality (F.tensorPowComparison X) h).symm
end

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
  have key : (F.pullbackExteriorPowerIso (b ≫ h) n).inv ≫
      (pullbackComp b h).inv.app ((exteriorPower n).obj F) ≫
        (pullback b).map (F.pullbackExteriorPowerIso h n).hom ≫
          (((pullback h).obj F).pullbackExteriorPowerIso b n).hom =
        (exteriorPower n).map ((pullbackComp b h).inv.app F) := by
    rw [Iso.inv_comp_eq, pullbackExteriorPowerIso_hom, pullbackExteriorPowerIso_hom,
      pullbackExteriorPowerIso_hom]
    exact (TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp b h n F).symm
  sorry
end AlgebraicGeometry.Scheme.Modules
