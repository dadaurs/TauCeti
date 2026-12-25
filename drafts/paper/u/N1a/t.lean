import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.Pow
import TauCeti.AlgebraicGeometry.VectorBundle.Perfection
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Sections
import Mathlib.Tactic.Linter
open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
universe u
namespace TauCeti
variable {p : ℕ} [Fact p.Prime]
noncomputable example {Y : Scheme.{u}} (E : Y.Modules) {A : PerfAlg.{u} p}
    (x : (perfectPoints p Y).obj A) (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    ((pointModuleFunctor p Y).obj E).value x := E.pointModuleValue x a
example {Y : Scheme.{u}} [Y.IsPerfect p] (E : Y.Modules)
    [E.IsQuasicoherent] (s : Γ(E, ⊤)) {A : PerfAlg.{u} p} (x : (perfectPoints p Y).obj A) :
    PointModule.eval ((E.pointModuleSectionsEquiv (p := p)).symm s) x =
      E.pointModuleValue x (Scheme.Hom.pullbackSections x E ⊤ s) := by simp
example {Y : Scheme.{u}} [Y.IsPerfect p] (E : Y.Modules)
    [E.IsQuasicoherent] (s : Γ(E, ⊤)) {A : PerfAlg.{u} p} (x : (perfectPoints p Y).obj A) :
    PointModule.eval ((E.pointModuleSectionsEquiv (p := p)).symm s) x =
      E.pointModuleValue x (Scheme.Hom.pullbackSections x E ⊤ s) := E.eval_pointModuleSectionsEquiv_symm s x
example {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (E : Y.Modules)
    {A : PerfAlg.{u} p} (y : (perfectPoints p Y').obj A)
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (E.pointModuleValue (p := p) (A := A) (y ≫ g) a) =
      ((Scheme.Modules.pullback g).obj E).pointModuleValue y
        (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a) :=
  g.appAt_pointModuleFunctorPullbackIso_hom E y a
example {Y Y' : Scheme.{u}} [Y.IsPerfect p]
    [Y'.IsPerfect p] (g : Y' ⟶ Y) (E : Y.Modules) [E.IsQuasicoherent] (s : Γ(E, ⊤))
    {A : PerfAlg.{u} p} (y : (perfectPoints p Y').obj A) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (PointModule.eval ((E.pointModuleSectionsEquiv (p := p)).symm s) (y ≫ g)) =
      PointModule.eval ((Scheme.Modules.pointModuleSectionsEquiv (p := p) _).symm (g.pullbackSections E ⊤ s)) y :=
  g.appAt_pointModuleFunctorPullbackIso_hom_eval E y s
example {Y : Scheme.{u}} [Y.IsPerfect p] (E E' : Y.Modules) :
    Function.Bijective ((pointModuleFunctor p Y).map : (E ⟶ E') → _) :=
  (pointModuleFunctorFullyFaithful p Y).map_bijective E E'
example {Y Z : Scheme.{u}} [Y.IsPerfect p] :
    Function.Bijective (perfectPointsMap p : (Y ⟶ Z) → _) := bijective_perfectPointsMap
noncomputable example (p : ℕ) [Fact p.Prime] {Y Y' : Scheme.{u}}
    (g : Y' ⟶ Y) :
    pointModuleFunctor p Y ⋙ PointModule.pullback (perfectPointsMap p g) ≅
      Scheme.Modules.pullback g ⋙ pointModuleFunctor p Y' := pointModuleFunctorPullbackIso p g
example {Y : Scheme.{u}} (E : Y.Modules) (m : ℕ)
    (i : (pointModuleFunctor p Y).obj (tensorPow E m) ≅
      tensorPow ((pointModuleFunctor p Y).obj E) m) {A : PerfAlg.{u} p} (x : (perfectPoints p Y).obj A)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    PointModule.appAt i.hom x
        (Scheme.Modules.pointModuleValue _ x (((Scheme.Modules.pullback x).mapTensorPowIso E m).inv.app ⊤
          (Scheme.Modules.tensorPowSection a m))) =
      PointModule.pow (E.pointModuleValue x a) m := sorry
example (A : PerfAlg.{u} p) : (Spec A.obj).IsPerfect p := inferInstance
example (A : PerfAlg.{u} p) {W : (Spec A.obj).Opens} (hW : IsAffineOpen W) :
    ∃ f : A ⟶ perfectSections p (Spec A.obj) W, Spec.map f.hom = hW.fromSpec :=
  hW.exists_specMap_eq_fromSpec
example {Y : Scheme.{u}} {E E' : Y.Modules} (φ : E ⟶ E') {A : PerfAlg.{u} p} (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) := φ.appAt_pointModuleFunctor_map x a
end TauCeti
#print axioms TauCeti.pointModuleFunctorFullyFaithful
#print axioms TauCeti.bijective_perfectPointsMap
#print axioms AlgebraicGeometry.Scheme.Hom.appAt_pointModuleFunctorPullbackIso_hom_eval
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Sections
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
#lint in TauCeti.RingTheory.Perfect.PointModule.Hom
#lint in TauCeti.AlgebraicGeometry.Modules.Sections.AffineGluing
#lint in TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion
#lint in TauCeti.AlgebraicGeometry.Sites.Big.Pullback
