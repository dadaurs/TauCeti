import Batteries.Linter
import Mathlib.Tactic.Linter
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower
open CategoryTheory MonoidalCategory TauCeti AlgebraicGeometry Functor.LaxMonoidal
open scoped TensorProduct
universe u
namespace TauCeti
variable {p : ℕ} {Y : Scheme.{u}} {A : PerfAlg.{u} p}
@[simp] theorem foo (x : Spec A.obj ⟶ Y) (r : A.obj) :
    PointModule.appAt (ε (pointModuleFunctor p Y)) x r = (𝟙_ Y.Modules).pointModuleValue x
      ((Scheme.Modules.pullbackObjUnitIso x).inv.app ⊤ ((Scheme.ΓSpecIso A.obj).inv r)) :=
  appAt_pointModuleFunctor_ε x r
@[simp] theorem foo2 (E E' : Y.Modules)
    (x : Spec A.obj ⟶ Y) (a : Γ((Scheme.Modules.pullback x).obj E, ⊤))
    (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    PointModule.appAt (μ (pointModuleFunctor p Y) E E') x
        (E.pointModuleValue x a ⊗ₜ[A.obj] E'.pointModuleValue x b) =
      (E ⊗ E').pointModuleValue x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a)) :=
  E.appAt_pointModuleFunctor_μ_tmul E' x a b
-- does the committed simp lemma fire?
example (E E' : Y.Modules) [E.IsQuasicoherent] [E'.IsQuasicoherent] (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    PointModule.appAt (pointModuleTensorIso p E E').hom x ((E ⊗ E').pointModuleValue x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a))) =
      (E.pointModuleValue x a ⊗ₜ[A.obj] E'.pointModuleValue x b :
        ((pointModuleFunctor p Y).obj E).value x ⊗[A.obj]
          ((pointModuleFunctor p Y).obj E').value x) := by simp
example (E : Y.Modules) [E.IsQuasicoherent] (m : ℕ) (x : Spec A.obj ⟶ Y) (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    PointModule.appAt (pointModuleTensorPowIso p E m).hom x
        ((tensorPow E m).pointModuleValue x
          (((Scheme.Modules.pullback x).mapTensorPowIso E m).inv.app ⊤ (Scheme.Modules.tensorPowSection a m))) =
      PointModule.pow (E.pointModuleValue x a) m := by simp
#check @pointModuleExteriorPowerIso
#check @pointModuleTensorIso_inv
#check @pointModuleTensorPowIso_pullback
#check @pointModuleTensorIso_hom_naturality
-- exterior naturality
example {E G : Y.Modules} [E.IsQuasicoherent] [G.IsQuasicoherent] (φ : E ⟶ G) (n : ℕ) :
    (pointModuleFunctor p Y).map ((Scheme.Modules.exteriorPower n).map φ) ≫ (pointModuleExteriorPowerIso p G n).hom =
      (pointModuleExteriorPowerIso p E n).hom ≫ (PresheafOfModulesOfCommRing.exteriorPower n).map ((pointModuleFunctor p Y).map φ) := sorry
end TauCeti
#lint
