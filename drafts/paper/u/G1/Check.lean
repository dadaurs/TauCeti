import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Ample
open AlgebraicGeometry TauCeti.AlgebraicGeometry
universe u
noncomputable def grassmannianDetClass {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ) :
    LineBundleClass (Scheme.Modules.grassmannian E k) :=
  LineBundleClass.mk (Scheme.Modules.grassmannianUniversalQuotient E k).det

theorem isRelativelyAmple_grassmannianDetClass {X : Scheme.{u}} (E : X.Modules)
    [E.IsQuasicoherent] [E.IsFiniteType] (k : ℕ) :
    (grassmannianDetClass E k).IsRelativelyAmple (Scheme.Modules.grassmannianToBase E k) :=
  E.isRelativelyAmple_det_grassmannianUniversalQuotient k
#print axioms isRelativelyAmple_grassmannianDetClass
#print axioms Scheme.Modules.isRelativelyVeryAmple_det_grassmannianUniversalQuotient
#print axioms Scheme.Modules.isFiniteType_exteriorPower
#print axioms SheafOfModules.epi_exteriorPowerMul
example {X : Scheme.{u}} (n : ℕ) (M : X.Modules) [M.IsFiniteType] :
    ((Scheme.Modules.exteriorPower n).obj M).IsFiniteType := inferInstance
