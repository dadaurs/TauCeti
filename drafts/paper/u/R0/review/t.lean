module
public import TauCeti.RingTheory.Flat.BaseChangeSubmodule
public import TauCeti.RingTheory.Ideal.TensorProduct
public import TauCeti.RingTheory.Perfect.PointModule.Pow
public import TauCeti.RingTheory.Perfect.VCoverDescent
open TensorProduct TauCeti CategoryTheory
universe u
theorem X {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P] [Module.Flat A P] {B : Type*} [CommRing B] [Algebra A B] {x : P} :
    (1 : B) ⊗ₜ[A] x = 0 ↔ x ∈ RingHom.ker (algebraMap A B) • (⊤ : Submodule A P) := by
  have h0 : (RingHom.ker (algebraMap A B)).map (algebraMap A B) = ⊥ :=
    (Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl
  refine ⟨fun h ↦ Module.Flat.mem_smul_top_of_one_tmul_mem (S := B) (by rw [h0]; exact le_rfl)
    (h ▸ zero_mem _), fun h ↦ ?_⟩
  simpa [h0] using _root_.TensorProduct.one_tmul_mem_map_smul_top (S := B) h
section
variable {p : ℕ} {F G H : PerfAlg.{u} p ⥤ Type u} {A B C : PerfAlg.{u} p}
namespace TauCeti.PointModule
theorem Z {M : PointModule F} (s : M.sections) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y) :
  M.restrict f h (eval s x) = eval s y := by simp
theorem Z4 {M : PointModule F} (s : M.sections) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y) :
  (M.restrict f h (eval s x) : M.value y) = eval s y := by simp
theorem Z5 {M : PointModule F} (s : M.sections) (f : A ⟶ B) (x : F.obj A)  :
  (M.restrict f rfl (eval s x) : M.value (F.map f x)) = eval s (F.map f x) := by simp
theorem Z6 {M : PointModule F} (s t : M.sections) (f : A ⟶ B) (x : F.obj A) (h : eval s (F.map f x) = eval t (F.map f x)) :
  (M.restrict f rfl (eval s x) : M.value (F.map f x)) = eval t (F.map f x) := by simp [h]
end TauCeti.PointModule
end
theorem ES (p : ℕ) [Fact p.Prime] {A : Type u}
    [CommRing A] [PerfectRing A p] (hA : (p : A) = 0) {κ : Type} [_root_.Finite κ] {B : κ → Type u}
    [∀ k, CommRing (B k)] [∀ k, IsReduced (B k)] [∀ k, Algebra A (B k)]
    (hB : (RingHom.pi fun k ↦ algebraMap A (B k)).IsVCover) {P : Type*} [AddCommGroup P]
    [Module A P] [Module.Flat A P] (t : ∀ k, P ⊗[A] B k)
    (ht : ∀ k l, (Algebra.TensorProduct.includeLeft : B k →ₐ[A] B k ⊗[A] B l).toLinearMap.lTensor P
      (t k) = (Algebra.TensorProduct.includeRight : B l →ₐ[A] B k ⊗[A] B l).toLinearMap.lTensor P
        (t l)) :
    ∃! x : P, ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
  classical
  have := Fintype.ofFinite κ
  have hB' : (algebraMap A (∀ k, B k)).IsVCover := hB
  have hone : (1 : ∀ k, B k) = ∑ k, Pi.single k 1 := (Finset.univ_sum_single 1).symm
  let y : P ⊗[A] (∀ k, B k) := (TensorProduct.piRight A A P B).symm t
  have hy (x : P) : x ⊗ₜ[A] (1 : ∀ k, B k) = y ↔ ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
    simp [y, LinearEquiv.eq_symm_apply, funext_iff]
  have hy' : y = ∑ k, (LinearMap.single A B k).lTensor P (t k) := by
    refine (LinearEquiv.symm_apply_eq _).mpr (funext fun k ↦ ?_)
    sorry
  sorry
