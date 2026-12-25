import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Ample
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul.Epi
import Batteries.Linter
open AlgebraicGeometry TauCeti.AlgebraicGeometry
universe u
set_option pp.explicit false
example {X : Scheme.{u}} (n : ℕ) (M : X.Modules) [M.IsFiniteType] :
    ((Scheme.Modules.exteriorPower n).obj M).IsFiniteType := inferInstance
