import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Linter
open CategoryTheory Opposite AlgebraicGeometry
universe u
namespace TauCeti
attribute [simp] appAt_pointModuleFunctorPullbackIso_hom
variable {p : ℕ}
example {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (E : Y.Modules)
    {A : PerfAlg.{u} p} (y : Spec A.obj ⟶ Y')
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (pointModuleValue (p := p) (A := A) E (y ≫ g) a) =
      pointModuleValue ((Scheme.Modules.pullback g).obj E) y
        (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a) := by simp
example {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (E : Y.Modules)
    {A : PerfAlg.{u} p} (y : Spec A.obj ⟶ Y')
    (a : Γ((Scheme.Modules.pullback y).obj ((Scheme.Modules.pullback g).obj E), ⊤)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).inv.app E) y
        (pointModuleValue (p := p) (A := A) _ y a) =
      pointModuleValue (p := p) (A := A) E (y ≫ g)
        (((Scheme.Modules.pullbackComp y g).hom.app E).app ⊤ a) := by
  apply (PointModule.bijective_appAt_hom ((pointModuleFunctorPullbackIso p g).app E) y).injective
  refine Eq.trans ?_ ((appAt_pointModuleFunctorPullbackIso_hom g E y _).trans (congrArg _ (((Scheme.Modules.pullbackComp y g).app E).modules_hom_inv_id_app_apply ⊤ a))).symm
  exact congr(PointModule.appAt $((pointModuleFunctorPullbackIso p g).inv_hom_id_app E) y _)
#check @pointModuleValue
#check @pointModuleFunctor_value_ext
#check @existsUnique_pointModuleValue_pullbackSectionsLE_eq
#check @appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE
#check @appAt_pointModuleFunctorPullbackIso_hom_eval
#check @bijective_perfectPointsMap
#check @exists_specMap_eq_fromSpec
#check @specMap_comp_app
#check @restrict_pointModuleValue
#check @PointModule.homMk
end TauCeti
