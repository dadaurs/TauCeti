module
public import TauCeti.RingTheory.Perfect.VCoverDescent
public import Mathlib.LinearAlgebra.TensorProduct.Pi
open TensorProduct
universe u
theorem ES {A : Type u} [CommRing A] {κ : Type} [Fintype κ] [DecidableEq κ] {B : κ → Type u}
    [∀ k, CommRing (B k)] [∀ k, Algebra A (B k)] {P : Type*} [AddCommGroup P]
    [Module A P] (t : ∀ k, P ⊗[A] B k) (x : P) : 
    x ⊗ₜ[A] (1 : ∀ k, B k) = ∑ k, (LinearMap.single A B k).lTensor P (t k) ↔ ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
  have h : (TensorProduct.piRight A A P B).symm t = ∑ k, (LinearMap.single A B k).lTensor P (t k) := by
    simp [TensorProduct.piRight, TensorProduct.piRightInv, LinearMap.lsum_apply, LinearMap.lTensor]
    rfl
  rw [← h, LinearEquiv.eq_symm_apply, funext_iff]
  simp
theorem ES2 {A : Type u} [CommRing A] {κ : Type} [Fintype κ] [DecidableEq κ] {B : κ → Type u}
    [∀ k, CommRing (B k)] [∀ k, Algebra A (B k)] {P : Type*} [AddCommGroup P]
    [Module A P] (t : ∀ k, P ⊗[A] B k) : 
    TensorProduct.piRight A A P B (∑ k, (LinearMap.single A B k).lTensor P (t k)) = t := by
  have h (k) (z : P ⊗[A] B k) : TensorProduct.piRight A A P B ((LinearMap.single A B k).lTensor P z) = Pi.single k z := by
    induction z with
    | zero => simp
    | tmul a b => ext j; simp [TensorProduct.tmul_single]
    | add a b h h' => simp only [map_add, h, h', Pi.single_add]
  simp only [map_sum, h, Finset.univ_sum_single]
