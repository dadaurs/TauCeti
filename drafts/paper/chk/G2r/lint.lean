import TauCeti.AlgebraicGeometry.Grassmannian.Perfect.Projective
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import Batteries.Linter
import Mathlib.Tactic.Linter
#lint- in TauCeti.AlgebraicGeometry.Grassmannian.Perfect
#lint- in TauCeti.AlgebraicGeometry.Grassmannian.Relative.AffinePoints
#lint- in TauCeti.AlgebraicGeometry.Frobenius.Perfection.Points
#lint- in TauCeti.RingTheory.Perfect.PointModule
open AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti TauCeti.AlgebraicGeometry CategoryTheory
universe u
noncomputable example {X : Scheme.{u}} {r : ℕ} {E : FiniteLocallyFreeSheaf X} (hE : ∀ x, E.rank x = r) :
  E.det.obj ≅ (Modules.exteriorPower r).obj E.obj :=
  eqToIso (FiniteLocallyFreeSheaf.det_obj E) ≪≫ (locallyConstantExteriorPowerIso E.rank hE).app E.obj
#check @appAt_pointModuleGrassmannianQuotientπ
