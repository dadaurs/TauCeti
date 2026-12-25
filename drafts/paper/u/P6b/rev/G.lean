import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Ample
import Mathlib.AlgebraicGeometry.Morphisms.Separated
open CategoryTheory AlgebraicGeometry TensorProduct TauCeti TauCeti.AlgebraicGeometry Limits
universe u
variable {p : ℕ} [Fact p.Prime]

theorem ext_of_fields {Y : Scheme.{u}} [Y.IsSeparated] {A : PerfAlg.{u} p} {x y : Spec A.obj ⟶ Y}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      Spec.map φ.hom ≫ x = Spec.map φ.hom ≫ y) : x = y := by
  have hinj : Function.Injective (equalizer.ι x y).appTop := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A.obj).hom).injective
    refine PerfAlg.eq_of_forall_isField fun K hK φ ↦ ?_
    have h1 : (Spec.map φ.hom).appTop a = 0 := by
      rw [← equalizer.lift_ι (Spec.map φ.hom) (h K hK φ), Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, ha, map_zero]
    have h2 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φ.hom) a
    simp only [CommRingCat.comp_apply] at h2
    rw [h1, map_zero] at h2
    rw [map_zero, map_zero]
    exact h2.symm
  have : IsIso (equalizer.ι x y) := IsClosedImmersion.isIso_of_injective_of_isAffine hinj
  exact (cancel_epi (equalizer.ι x y)).mp (equalizer.condition x y)

theorem gen {Y : Scheme.{u}} {L : InvertibleSheaf Y}
    (hL : (LineBundleClass.mk L).IsAmple) {A : PerfAlg.{u} p}
    {x y : Spec A.obj ⟶ Y} (hxy : x ≠ y) :
    ∃ m > 0, ∃ s t : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      (PointModule.eval s x ⊗ₜ[A.obj] PointModule.eval t y :
        _ ⊗[A.obj] ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).value y) ≠
        PointModule.eval t x ⊗ₜ[A.obj] PointModule.eval s y := by
  have := hL.isSeparated
  obtain ⟨K, hK, φ, h⟩ : ∃ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      Spec.map φ.hom ≫ x ≠ Spec.map φ.hom ≫ y := by
    by_contra! H
    exact hxy (ext_of_fields H)
  obtain ⟨m, hm, s, t, hst⟩ := hL.exists_pointModule_eval_tmul_ne hK h
  refine ⟨m, hm, s, t, fun H ↦ hst ?_⟩
  let M := (pointModuleFunctor p Y).obj (tensorPow L.obj m)
  let fx : M.value x →ₛₗ[φ.hom.hom] M.value (A := K) (Spec.map φ.hom ≫ x) :=
    { toFun := M.restrict φ rfl
      map_add' := map_add _
      map_smul' := M.restrict_smul φ rfl }
  let fy : M.value y →ₛₗ[φ.hom.hom] M.value (A := K) (Spec.map φ.hom ≫ y) :=
    { toFun := M.restrict φ rfl
      map_add' := map_add _
      map_smul' := M.restrict_smul φ rfl }
  have hx (s : M.sections) : fx (PointModule.eval s x) = PointModule.eval s _ :=
    PointModule.restrict_eval s φ rfl
  have hy (s : M.sections) : fy (PointModule.eval s y) = PointModule.eval s _ :=
    PointModule.restrict_eval s φ rfl
  have := congrArg (TensorProduct.map fx fy) H
  rwa [TensorProduct.map_tmul, TensorProduct.map_tmul, hx, hx, hy, hy] at this
#print axioms gen
