import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower
import TauCeti.AlgebraicGeometry.Sites.Big.Tensor
import TauCeti.AlgebraicGeometry.Sites.Big.ExteriorPower
import TauCeti.RingTheory.Perfect.PointModule.Elementwise
import TauCeti.CategoryTheory.Monoidal.TensorPow.LaxMonoidalFunctor
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Basic
import Mathlib.Tactic.Linter
import Batteries.Tactic.Lint

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

universe u
namespace TauCeti
variable {p : ℕ} [Fact p.Prime]

/-- Tensor products of quasi-coherent modules. -/
noncomputable def chkI (p : ℕ) [Fact p.Prime] {Y : Scheme.{u}} (E E' : Y.Modules)
    [E.IsQuasicoherent] [E'.IsQuasicoherent] :
    (pointModuleFunctor p Y).obj (E ⊗ E') ≅
      (pointModuleFunctor p Y).obj E ⊗ (pointModuleFunctor p Y).obj E' := TauCeti.pointModuleTensorIso p E E'

theorem chk_pointModuleTensorIso_hom_naturality {Y : Scheme.{u}} {E E' G G' : Y.Modules}
    [E.IsQuasicoherent] [E'.IsQuasicoherent] [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (φ : E ⟶ G) (φ' : E' ⟶ G') :
    (pointModuleFunctor p Y).map (φ ⊗ₘ φ') ≫ (pointModuleTensorIso p G G').hom =
      (pointModuleTensorIso p E E').hom ≫
        ((pointModuleFunctor p Y).map φ ⊗ₘ (pointModuleFunctor p Y).map φ') := TauCeti.pointModuleTensorIso_hom_naturality φ φ'

/-- Tensor powers, by iterating `pointModuleTensorIso`. -/
noncomputable def chkP (p : ℕ) [Fact p.Prime] {Y : Scheme.{u}} (E : Y.Modules)
    [E.IsQuasicoherent] (m : ℕ) :
    (pointModuleFunctor p Y).obj (tensorPow E m) ≅
      tensorPow ((pointModuleFunctor p Y).obj E) m := TauCeti.pointModuleTensorPowIso p E m

theorem chk_pointModuleTensorPowIso_hom_naturality {Y : Scheme.{u}} {E G : Y.Modules}
    [E.IsQuasicoherent] [G.IsQuasicoherent] (φ : E ⟶ G) (m : ℕ) :
    (pointModuleFunctor p Y).map (tensorPowMap φ m) ≫ (pointModuleTensorPowIso p G m).hom =
      (pointModuleTensorPowIso p E m).hom ≫
        tensorPowMap ((pointModuleFunctor p Y).map φ) m := TauCeti.pointModuleTensorPowIso_hom_naturality φ m

/-- The isomorphism carries the `m`-th power of an element `a` of `Γ(Spec A, x^* E)` to the power of
the corresponding element of the module of points. -/
theorem chk_appAt_pointModuleTensorPowIso_hom {Y : Scheme.{u}} (E : Y.Modules) [E.IsQuasicoherent]
    (m : ℕ) {A : PerfAlg.{u} p} (x : (perfectPoints p Y).obj A)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    PointModule.appAt (pointModuleTensorPowIso p E m).hom x
        (Scheme.Modules.pointModuleValue _ x (((Scheme.Modules.pullback x).mapTensorPowIso E m).inv.app ⊤
          (Scheme.Modules.tensorPowSection a m))) =
      PointModule.pow (E.pointModuleValue x a) m := E.appAt_pointModuleTensorPowIso_hom m x a

/-- The isomorphism carries powers of sections to powers of sections. -/
theorem chk_appAt_pointModuleTensorPowIso_hom_eval {Y : Scheme.{u}} [Y.IsPerfect p] (E : Y.Modules)
    [E.IsQuasicoherent] (m : ℕ) (s : Γ(E, ⊤)) {A : PerfAlg.{u} p} (x : (perfectPoints p Y).obj A) :
    PointModule.appAt (pointModuleTensorPowIso p E m).hom x
        (PointModule.eval (((tensorPow E m).pointModuleSectionsEquiv (p := p)).symm
          (Scheme.Modules.tensorPowSection s m)) x) =
      PointModule.pow (PointModule.eval ((E.pointModuleSectionsEquiv (p := p)).symm s) x) m := E.appAt_pointModuleTensorPowIso_hom_eval m x s

/-- Compatibility of tensor powers with pullback. -/
theorem chk_pointModuleTensorPowIso_pullback {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (E : Y.Modules)
    [E.IsQuasicoherent] (m : ℕ) :
    (PointModule.pullback (perfectPointsMap p g)).map (pointModuleTensorPowIso p E m).hom ≫
        (PointModule.pullbackTensorPowIso (perfectPointsMap p g) _ m).hom ≫
          tensorPowMap ((pointModuleFunctorPullbackIso p g).hom.app E) m =
      (pointModuleFunctorPullbackIso p g).hom.app (tensorPow E m) ≫
        (pointModuleFunctor p Y').map ((Scheme.Modules.pullback g).mapTensorPowIso E m).hom ≫
          (pointModuleTensorPowIso p ((Scheme.Modules.pullback g).obj E) m).hom := TauCeti.pointModuleTensorPowIso_pullback E g m

/-- Compatibility with `(E ^ m) ^ k ≅ E ^ (m * k)`. -/
theorem chk_pointModuleTensorPowIso_tensorPowMulIso {Y : Scheme.{u}} (E : Y.Modules)
    [E.IsQuasicoherent] (m k : ℕ) :
    (pointModuleFunctor p Y).map (tensorPowMulIso E m k).hom ≫
        (pointModuleTensorPowIso p E (m * k)).hom =
      (pointModuleTensorPowIso p (tensorPow E m) k).hom ≫
        tensorPowMap (pointModuleTensorPowIso p E m).hom k ≫
          (tensorPowMulIso ((pointModuleFunctor p Y).obj E) m k).hom := TauCeti.pointModuleTensorPowIso_tensorPowMulIso E m k

/-- Exterior powers of quasi-coherent modules. -/
theorem chk_nonempty_pointModuleFunctor_exteriorPower_iso {Y : Scheme.{u}} (E : Y.Modules)
    [E.IsQuasicoherent] (r : ℕ) :
    Nonempty ((pointModuleFunctor p Y).obj ((Scheme.Modules.exteriorPower r).obj E) ≅
      (PresheafOfModulesOfCommRing.exteriorPower r).obj ((pointModuleFunctor p Y).obj E)) := ⟨pointModuleExteriorPowerIso p E r⟩

end TauCeti

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in [`TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Pow, `TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower, `TauCeti.AlgebraicGeometry.Sites.Big.Tensor, `TauCeti.AlgebraicGeometry.Sites.Big.ExteriorPower, `TauCeti.RingTheory.Perfect.PointModule.Elementwise, `TauCeti.CategoryTheory.Monoidal.TensorPow.LaxMonoidalFunctor, `TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Tensor.Basic] do
    let some i := env.getModuleIdx? m | throwError "no"
    for n in env.header.moduleData[i.toNat]!.constNames do
      unless n.isInternalDetail do
        let ax ← liftCoreM (collectAxioms n)
        let bad := ax.filter fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
        logInfo m!"{n} {bad}"
