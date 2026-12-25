import TauCeti.RingTheory.Perfect.PointModule.Pow
open CategoryTheory TauCeti PointModule
universe u
theorem Z1 {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} {A : PerfAlg.{u} p} (η : F ⟶ G) (M : PointModule G) (m : ℕ) (s : M.sections) (x : F.obj A) :
    eval (mapSection (pullbackTensorPowIso η M m).hom (pullbackSection η (sectionPow s m))) x =
      eval (sectionPow (pullbackSection η s) m) x := by
  simp
