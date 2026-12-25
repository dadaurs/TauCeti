module
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections

import all TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.ExteriorPower
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.Elementwise
public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} {Y : Scheme.{u}} (E : Y.Modules) (n : ℕ) {A : PerfAlg.{u} p} (x : Spec A.obj ⟶ Y)

/-- The map from the exterior power of the value `Γ(Spec A, x^* E)` to the value
`Γ(Spec A, x^* (⋀ⁿ E))`, which sends a wedge of sections of `x^* E` to their wedge product as a
section of `⋀ⁿ x^* E ≅ x^* (⋀ⁿ E)`. -/
private noncomputable def pointExteriorPower :
    (((pointModuleFunctor p Y).obj E).value x).exteriorPower n ⟶
      ((pointModuleFunctor p Y).obj ((Scheme.Modules.exteriorPower n).obj E)).value x :=
  (ModuleCat.restrictScalarsExteriorPowerComparison (Scheme.ΓSpecIso A.obj).inv.hom n).app
      ((Scheme.Modules.sectionsFunctor ⊤).obj ((Scheme.Modules.pullback x).obj E)) ≫
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso A.obj).inv.hom).map
      (((Scheme.Modules.pullback x).obj E).exteriorPowerSections ⊤ n ≫
        (Scheme.Modules.sectionsFunctor ⊤).map (E.pullbackExteriorPowerIso x n).inv)

/-- The value of `TauCeti.pointExteriorPower` on a wedge. -/
private theorem pointExteriorPower_mk (a : Fin n → Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    pointExteriorPower E n x
        (ModuleCat.exteriorPower.mk fun k ↦ E.pointModuleValue (p := p) x (a k)) =
      ((Scheme.Modules.exteriorPower n).obj E).pointModuleValue x
        ((E.pullbackExteriorPowerIso x n).inv.app ⊤
          (((Scheme.Modules.pullback x).obj E).exteriorPowerSections ⊤ n
            (ModuleCat.exteriorPower.mk a))) := by
  rw [pointExteriorPower]
  exact congrArg (fun z ↦ ((Scheme.Modules.exteriorPower n).obj E).pointModuleValue (p := p) x
        ((E.pullbackExteriorPowerIso x n).inv.app ⊤
          (((Scheme.Modules.pullback x).obj E).exteriorPowerSections ⊤ n z)))
    (ModuleCat.restrictScalarsExteriorPowerComparison_app_mk (Scheme.ΓSpecIso A.obj).inv.hom n _ a)

private instance isIso_pointExteriorPower [E.IsQuasicoherent] :
    IsIso (pointExteriorPower E n x) := by
  have := ModuleCat.isIso_restrictScalarsExteriorPowerComparison_app_of_bijective
    (Scheme.ΓSpecIso A.obj).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A.obj).inv) n
    ((Scheme.Modules.sectionsFunctor ⊤).obj ((Scheme.Modules.pullback x).obj E))
  have : IsIso (((Scheme.Modules.pullback x).obj E).exteriorPowerSections ⊤ n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (Scheme.Modules.bijective_exteriorPowerSections _ (isAffineOpen_top _) n)
  rw [pointExteriorPower]
  infer_instance
