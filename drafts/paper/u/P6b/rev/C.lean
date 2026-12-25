import Batteries.Tactic.Lint
import Mathlib.Tactic.Linter
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Ample
open CategoryTheory AlgebraicGeometry TensorProduct TauCeti TauCeti.AlgebraicGeometry
universe u
variable {p : ℕ} [Fact p.Prime]
theorem exists_section_ne_zero_of_isAmple {Y : Scheme.{u}} {L : InvertibleSheaf Y}
    (hL : (LineBundleClass.mk L).IsAmple) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (x : (perfectPoints p Y).obj K) :
    ∃ m > 0, ∃ s : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      PointModule.eval s x ≠ 0 :=
  have := hK.nontrivial
  hL.exists_pointModule_eval_ne_zero x

theorem exists_sections_separating_of_isAmple {Y : Scheme.{u}} {L : InvertibleSheaf Y}
    (hL : (LineBundleClass.mk L).IsAmple) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {x y : (perfectPoints p Y).obj K} (hxy : x ≠ y) :
    ∃ m > 0, ∃ s t : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      (PointModule.eval s x ⊗ₜ[K.obj] PointModule.eval t y :
        _ ⊗[K.obj] ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).value y) ≠
        PointModule.eval t x ⊗ₜ[K.obj] PointModule.eval s y :=
  hL.exists_pointModule_eval_tmul_ne hK hxy
#print axioms exists_section_ne_zero_of_isAmple
#print axioms exists_sections_separating_of_isAmple
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Ample
#print axioms LineBundleClass.IsAmple.exists_pointModule_eval_ne_zero
#print axioms LineBundleClass.IsAmple.exists_pointModule_eval_tmul_ne
