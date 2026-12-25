module
public import Mathlib.RingTheory.Grassmannian
public import TauCeti.RingTheory.Perfect.PointModule.Basic
import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange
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
  have := hfin x; have := hfin y; have := hproj x; have := hproj y
  refine .of_span_range_eq_top_of_rankAtStalk_eq ?_ fun m _ ↦ (hrank y _).trans (hrank x _).symm
  have h₁ := (hM.isBaseChange f h rfl (l := l) fun _ ↦ rfl).span_range_eq_top
  have h₂ : LinearMap.range (appAt φ y).hom = ⊤ := LinearMap.range_eq_top.mpr (hφ y)
  rw [eq_top_iff, ← h₂, LinearMap.range_eq_map, ← h₁, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨appAt φ x a, (appAt_restrict φ f h a).symm⟩

#print axioms IsCartesian.isVectorBundle_of_surjective'
end TauCeti.PointModule
