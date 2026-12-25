module
public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Pullback
public section
open CategoryTheory TauCeti
universe u
noncomputable def t {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} (η : F ⟶ G) (M : PointModule G) (n : ℕ) :
  (PresheafOfModulesOfCommRing.exteriorPower n).obj ((PointModule.pullback η).obj M) ≅ 
  (PointModule.pullback η).obj ((PresheafOfModulesOfCommRing.exteriorPower n).obj M) := 
  asIso ((TauCeti.PresheafOfModules.pushforwardExteriorPowerComparison (F := (NatTrans.mapElements η).op)
    (S := pointRing F) (R := pointRing G) (𝟙 _) n).app M)
