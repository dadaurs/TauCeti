module
public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.RingTheory.Perfect.VCoverDescent
import Mathlib.LinearAlgebra.TensorProduct.Pi
public section
open TensorProduct
universe u
theorem X (p : ℕ) [Fact p.Prime] {A : Type u}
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
  obtain ⟨y, rfl⟩ := (TensorProduct.piRight A A P B).surjective t
  have hy (x : P) : x ⊗ₜ[A] (1 : ∀ k, B k) = y ↔
      ∀ k, x ⊗ₜ[A] (1 : B k) = TensorProduct.piRight A A P B y k := by
    rw [← (TensorProduct.piRight A A P B).injective.eq_iff, funext_iff]
    simp
  have hproj (k : κ) (z : P ⊗[A] ∀ k, B k) :
      TensorProduct.piRight A A P B z k = (LinearMap.proj (R := A) (φ := B) k).lTensor P z := by
    induction z with
    | tmul a b => simp
    | add z w hz hw => rw [map_add, map_add, Pi.add_apply, hz, hw]
  -- An element of `P ⊗ (∏ B ⊗ ∏ B)` is determined by its images in the `P ⊗ (B k ⊗ B l)`.
  have hsum (z : P ⊗[A] ((∀ k, B k) ⊗[A] ∀ k, B k)) :
      z = ∑ k, ∑ l, (TensorProduct.map (LinearMap.single A B k) (LinearMap.single A B l)).lTensor P
        ((TensorProduct.map (LinearMap.proj (R := A) (φ := B) k)
          (LinearMap.proj (R := A) (φ := B) l)).lTensor P z) := by
    simp_rw [← LinearMap.lTensor_comp_apply, ← TensorProduct.map_comp, ← LinearMap.sum_apply, ← LinearMap.lTensor_sum]
    have : ∑ k, ∑ l, TensorProduct.map (LinearMap.single A B k ∘ₗ LinearMap.proj k)
      (LinearMap.single A B l ∘ₗ LinearMap.proj l) = LinearMap.id := by
        ext a b
        simp [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, Finset.univ_sum_single]
    rw [this]; simp
  obtain ⟨x, hx⟩ := (hB'.lTensor_includeLeft_eq_lTensor_includeRight_iff p P hA (y := y)).mp <| by
    rw [hsum (LinearMap.lTensor P _ y), hsum (LinearMap.lTensor P (AlgHom.toLinearMap Algebra.TensorProduct.includeRight) y)]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
    have := ht k l
    simp only [hproj, ← LinearMap.lTensor_comp_apply] at this ⊢
    convert this using 3 <;> ext <;> simp
  exact ⟨x, (hy x).mp hx, fun x' hx' ↦ hB'.injective_mk_flip_one_of_perfectRing p P
    (((hy x').mpr hx').trans hx.symm)⟩
