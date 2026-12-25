import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower
open CategoryTheory MonoidalCategory AlgebraicGeometry Functor.LaxMonoidal TauCeti
universe u
variable {p : ℕ} {Y : Scheme.{u}} {A : PerfAlg.{u} p}
example (x : Spec A.obj ⟶ Y) (r : A.obj) :
    PointModule.appAt (ε (pointModuleFunctor p Y)) x r = (𝟙_ Y.Modules).pointModuleValue x
      ((Scheme.Modules.pullbackObjUnitIso x).inv.app ⊤ ((Scheme.ΓSpecIso A.obj).inv r)) := by simp
#print axioms TauCeti.pointModuleFunctorLaxMonoidal
#print axioms TauCeti.pointModuleExteriorPowerIso
#print axioms AlgebraicGeometry.Scheme.Modules.appAt_pointModuleTensorPowIso_hom_eval
#print axioms TauCeti.pointModuleTensorPowIso_pullback
#print axioms TauCeti.isMonoidal_pointModuleFunctorPullbackIso_hom
