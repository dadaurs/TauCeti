import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower
open CategoryTheory MonoidalCategory TauCeti AlgebraicGeometry Functor.LaxMonoidal
open scoped TensorProduct
universe u
namespace TauCeti
variable {p : ℕ} {Y : Scheme.{u}} {A : PerfAlg.{u} p}
set_option pp.explicit true in
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
example (E E' : Y.Modules) [E.IsQuasicoherent] [E'.IsQuasicoherent] (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    PointModule.appAt (pointModuleTensorIso p E E').hom x ((E ⊗ E').pointModuleValue x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a))) =
      (E.pointModuleValue x a ⊗ₜ[A.obj] E'.pointModuleValue x b :
        ((pointModuleFunctor p Y).obj E).value x ⊗[A.obj]
          ((pointModuleFunctor p Y).obj E').value x) := by
  simp only [Scheme.Modules.appAt_pointModuleTensorIso_hom]
  trace_state
  rfl
end TauCeti
