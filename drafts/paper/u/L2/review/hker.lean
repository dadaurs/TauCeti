module
public import Mathlib.RingTheory.Grassmannian
public import TauCeti.RingTheory.Perfect.PointModule.Basic
import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.Perfect.PointModule.Quotient
public section
open CategoryTheory Opposite
universe u
namespace TauCeti.PointModule
variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M Q : PointModule F}

theorem IsCartesian.isVectorBundle_of_surjective' (hM : M.IsCartesian) (φ : M ⟶ Q)
    (hφ : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), Function.Surjective (appAt φ x)) {r : ℕ}
    (N : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), Module.Grassmannian A.obj (M.value x) r)
    (hN : ∀ ⦃A : PerfAlg.{u} p⦄ (x : F.obj A), LinearMap.ker (appAt φ x).hom = (N x).toSubmodule) :
    Q.IsVectorBundle r := by
  have e {A : PerfAlg.{u} p} (x : F.obj A) :
      (M.value x ⧸ (N x).toSubmodule) ≃ₗ[A.obj] Q.value x :=
    Submodule.quotEquivOfEq _ _ (hN x).symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective _ (hφ x)
  have hfin {A : PerfAlg.{u} p} (x : F.obj A) : Module.Finite A.obj (Q.value x) := .equiv (e x)
  have hproj {A : PerfAlg.{u} p} (x : F.obj A) : Module.Projective A.obj (Q.value x) :=
    .of_equiv (e x)
  have hrank {A : PerfAlg.{u} p} (x : F.obj A) (q) :
      Module.rankAtStalk (R := A.obj) (Q.value x) q = r := by
    rw [← Module.rankAtStalk_eq_of_equiv (e x), (N x).rankAtStalk_eq]
  refine ⟨isCartesian_iff.mpr fun A B f x y h ↦ ?_, hfin, hproj, hrank⟩
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  let := Module.compHom (Q.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := .of_compHom _ _ _
  have : IsScalarTower A.obj B.obj (Q.value y) := .of_compHom _ _ _
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  let l' : Q.value x →ₗ[A.obj] Q.value y := (Q.restrict f h).hom
  refine (Q.isIso_homEquiv_symm_restrict_iff f h rfl (l := l') fun _ ↦ rfl).mpr ?_
  rw [IsBaseChange.iff_liftBaseChange_bijective]
  have := hfin x; have := hfin y; have := hproj x; have := hproj y
  refine Module.bijective_of_surjective_of_rankAtStalk_eq (fun z ↦ ?_) (fun m _ ↦ ?_)
  · obtain ⟨m, rfl⟩ := hφ y z
    obtain ⟨t, rfl⟩ := ((IsBaseChange.iff_liftBaseChange_bijective ..).mp
      (hM.isBaseChange f h rfl (l := l) fun _ ↦ rfl)).surjective m
    refine ⟨((appAt φ x).hom.baseChange B.obj) t, ?_⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b a =>
      rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
      exact (congrArg (b • ·) (appAt_restrict φ f h a).symm).trans
        (map_smul (appAt φ y).hom b (l a)).symm
  · rw [Module.rankAtStalk_baseChange, hrank, hrank]
#print axioms IsCartesian.isVectorBundle_of_surjective'
end TauCeti.PointModule
