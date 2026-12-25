import TauCeti.AlgebraicGeometry.Grassmannian.Perfect.Projective
import Batteries.Tactic.Lint
import Mathlib.Tactic.Linter
#lint- in TauCeti.AlgebraicGeometry.Grassmannian.Perfect
#lint- in TauCeti.RingTheory.Perfect.PointModule.UniversalQuotient
#print axioms TauCeti.PointModule.IsUniversalQuotient.exists_isProjectiveOver_iso_perfectPoints
#print axioms AlgebraicGeometry.Scheme.Modules.appAt_pointModuleGrassmannianQuotientπ
#print axioms TauCeti.isUniversalQuotient_pointModuleGrassmannianQuotientπ
open AlgebraicGeometry CategoryTheory TauCeti
example {p : ℕ} {X : Scheme} {A : PerfAlg p} (E : X.Modules) [E.IsQuasicoherent] {k : ℕ}
    (y : Spec A.obj ⟶ E.grassmannian k) (a) := E.appAt_pointModuleGrassmannianQuotientπ y a
