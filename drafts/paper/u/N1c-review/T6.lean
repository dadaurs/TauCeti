import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower
open CategoryTheory MonoidalCategory TauCeti AlgebraicGeometry Functor.LaxMonoidal
open scoped TensorProduct
universe u
namespace TauCeti
variable {p : ℕ} {Y : Scheme.{u}} {A : PerfAlg.{u} p}
example (E E' : Y.Modules) [E.IsQuasicoherent] [E'.IsQuasicoherent] (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    PointModule.appAt (pointModuleTensorIso p E E').hom x ((E ⊗ E').pointModuleValue x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a))) =
      (E.pointModuleValue x a ⊗ₜ[A.obj] E'.pointModuleValue x b :
        ((pointModuleFunctor p Y).obj E).value x ⊗[A.obj]
          ((pointModuleFunctor p Y).obj E').value x) := by
  simp only [Scheme.Modules.appAt_pointModuleTensorIso_hom]
example (E E' : Y.Modules) [E.IsQuasicoherent] [E'.IsQuasicoherent] (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    PointModule.appAt (pointModuleTensorIso p E E').hom x ((E ⊗ E').pointModuleValue x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a))) =
      (E.pointModuleValue x a ⊗ₜ[A.obj] E'.pointModuleValue x b :
        ((pointModuleFunctor p Y).obj E).value x ⊗[A.obj]
          ((pointModuleFunctor p Y).obj E').value x) := by
  simp?
  rfl
example (E E' : Y.Modules) 
    (x : Spec A.obj ⟶ Y) (a : Γ((Scheme.Modules.pullback x).obj E, ⊤))
    (b : Γ((Scheme.Modules.pullback x).obj E', ⊤)) :
    PointModule.appAt (μ (pointModuleFunctor p Y) E E') x
        (E.pointModuleValue x a ⊗ₜ[A.obj] E'.pointModuleValue x b) =
      (E ⊗ E').pointModuleValue x
        ((μ (Scheme.Modules.pullback x) E E').app ⊤ (Scheme.Modules.tmulRight _ b a)) := by
  simp [Scheme.Modules.appAt_pointModuleFunctor_μ_tmul]
example (x : Spec A.obj ⟶ Y) (r : A.obj) :
    PointModule.appAt (ε (pointModuleFunctor p Y)) x r = (𝟙_ Y.Modules).pointModuleValue x
      ((Scheme.Modules.pullbackObjUnitIso x).inv.app ⊤ ((Scheme.ΓSpecIso A.obj).inv r)) := by
  simp [appAt_pointModuleFunctor_ε]
end TauCeti
