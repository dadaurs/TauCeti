import TauCeti.RingTheory.Perfect.PointModule.VCover
import TauCeti.RingTheory.Perfect.PointModule.Pow
open CategoryTheory Opposite TensorProduct MonoidalCategory TauCeti PointModule
universe u
variable {p : ℕ} {F G H K : PerfAlg.{u} p ⥤ Type u} {A B : PerfAlg.{u} p}
attribute [simp] PointModule.restrict_id PointModule.appAt_pullbackComp_hom_app PointModule.appAt_pullbackComp_inv_app
  PointModule.appAt_pullback_ε PointModule.appAt_pullback_μ_tmul PointModule.appAt_pullback_δ_tmul PointModule.appAt_pullback_η
  PointModule.appAt_tensorPowMulIso_hom_pow PointModule.appAt_tensorPowMap_pow PointModule.restrict_pow
  PointModule.appAt_pullbackTensorPowIso_hom_pow PointModule.pow_zero PointModule.zero_pow
example (M : PointModule F) (x : F.obj A) (h) (a : M.value x) : M.restrict (𝟙 A) h a = a := by simp
example (η : F ⟶ G) (θ : G ⟶ H) (M : PointModule H) (x : F.obj A)
    (a : ((pullback (η ≫ θ)).obj M).value x) :
    appAt ((pullbackComp η θ).hom.app M) x a = a := by simp
example (η : F ⟶ G) (x : F.obj A) (r : A.obj) :
    appAt (Functor.LaxMonoidal.ε (pullback η)) x r = r := by simp
example (η : F ⟶ G) (M N : PointModule G) (x : F.obj A)
    (a : M.value (η.app A x)) (b : N.value (η.app A x)) :
    appAt (Functor.LaxMonoidal.μ (pullback η) M N) x
        (a ⊗ₜ[A.obj] b : ((pullback η).obj M).value x ⊗[A.obj] ((pullback η).obj N).value x) =
      (a ⊗ₜ[A.obj] b : M.value (η.app A x) ⊗[A.obj] N.value (η.app A x)) := by simp
example (M : PointModule F) (m k : ℕ) (x : F.obj A) (a : M.value x) :
    appAt (tensorPowMulIso M m k).hom x (pow (pow a m) k) = pow a (m * k) := by simp
example  {M N : PointModule F}  {x : F.obj A} (φ : M ⟶ N) (a : M.value x) (m : ℕ) :
    appAt (tensorPowMap φ m) x (pow a m) = pow (appAt φ x a) m := by simp
example (M : PointModule F) (f : A ⟶ B)  {x : F.obj A}{y : F.obj B} (h : F.map f x = y)
    (a : M.value x) (m : ℕ) :
    (tensorPow M m : PointModule F).restrict f h (pow a m) =
      pow (M := M) (x := y) (M.restrict f h a) m := by simp
example (η : F ⟶ G) (M : PointModule G) (m : ℕ) (x : F.obj A)
    (a : M.value (η.app A x)) :
    appAt (pullbackTensorPowIso η M m).hom x (pow (M := M) (x := η.app A x) a m) =
      pow (M := (pullback η).obj M) (x := x) a m := by simp
-- P7a-like composition
example (η : F ⟶ G) (M : PointModule G) (m : ℕ) (s : M.sections) (x : F.obj A) :
    eval (mapSection (pullbackTensorPowIso η M m).hom (pullbackSection η (sectionPow s m))) x =
      eval (sectionPow (pullbackSection η s) m) x := by
  simp
example (η : F ⟶ G) (M : PointModule G) (m : ℕ) (s : M.sections) (x : F.obj A) :
    eval (mapSection (pullbackTensorPowIso η M m).hom (pullbackSection η (sectionPow s m))) x =
      eval (sectionPow (pullbackSection η s) m) x := by
  rw [eval_mapSection, eval_pullbackSection, eval_sectionPow, eval_sectionPow, eval_pullbackSection]
  exact appAt_pullbackTensorPowIso_hom_pow η M m x _
example (η : F ⟶ G) (θ : G ⟶ H) (M : PointModule H) (x : F.obj A) (s : M.sections) :
  appAt ((pullbackComp η θ).hom.app M) x (eval (pullbackSection (η ≫ θ) s) x) =
   eval (pullbackSection η (pullbackSection θ s)) x := by
  rw [appAt_pullbackComp_hom_app, eval_pullbackSection, eval_pullbackSection, eval_pullbackSection]
  rfl
/-- of_iso through the public API -/
theorem cart {M N : PointModule F} (φ : M ≅ N) (hM : M.IsCartesian) : N.IsCartesian := by
  refine isCartesian_iff.mpr fun A B f x y h ↦ ?_
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  let := Module.compHom (N.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := ⟨fun r b a ↦ mul_smul (f.hom.hom r) b a⟩
  have : IsScalarTower A.obj B.obj (N.value y) := ⟨fun r b a ↦ mul_smul (f.hom.hom r) b a⟩
  sorry
