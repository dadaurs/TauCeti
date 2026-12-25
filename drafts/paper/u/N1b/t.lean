import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Gluing
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.AffineOpens
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.AffineOpens
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import Mathlib.Tactic.Linter
open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
universe u
namespace TauCeti
variable {p : ℕ} [Fact p.Prime]
example {Y : Scheme.{u}} [Y.IsPerfect p] {r : ℕ}
    (M : PointModule (perfectPoints p Y)) (hM : M.IsVectorBundle r) :
    ∃ E : FiniteLocallyFreeSheaf Y, (∀ y, E.rank y = r) ∧
      Nonempty ((pointModuleFunctor p Y).obj E.obj ≅ M) := exists_pointModuleFunctor_iso M hM
example {Y : Scheme.{u}} {r : ℕ} (E : FiniteLocallyFreeSheaf Y)
    (hE : ∀ y, E.rank y = r) : ((pointModuleFunctor p Y).obj E.obj).IsVectorBundle r :=
  isVectorBundle_pointModuleFunctor E hE
end TauCeti
#print axioms TauCeti.exists_pointModuleFunctor_iso
#print axioms TauCeti.isVectorBundle_pointModuleFunctor
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Gluing
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
#lint in TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.AffineOpens
#lint in TauCeti.AlgebraicGeometry.Modules.Quasicoherent.AffineOpens
#lint in TauCeti.RingTheory.Perfect.PointModule.HomGluing
