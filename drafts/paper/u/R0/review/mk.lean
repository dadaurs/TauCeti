module
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Prime
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public section
open TensorProduct
variable {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P] [Module.Flat A P]
theorem Y {B : Type*} [CommRing B] [Algebra A B] {x : P} :
    (1 : B) ⊗ₜ[A] x = 0 ↔ x ∈ RingHom.ker (algebraMap A B) • (⊤ : Submodule A P) := by
  let j : (A ⧸ RingHom.ker (algebraMap A B)) →ₐ[A] B := Ideal.kerLiftAlg (Algebra.ofId A B)
  have hj : Function.Injective (j.toLinearMap.rTensor P) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Ideal.kerLiftAlg_injective (Algebra.ofId A B))
  rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker, ← map_eq_zero_iff _ hj]
  simp
