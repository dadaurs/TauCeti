/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Transporting a basis through a tensor product comparison

For a square of ring homomorphisms, an explicit tensor product comparison
with the expected formula on pure tensors transports a basis on one side
to the opposite side. The homomorphisms specify the scalar actions, so this
also works when two corners are the same ring with different actions.
-/

public noncomputable section

open scoped TensorProduct

namespace RingHom

variable {R S B D ι : Type*} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  (f : R →+* S) (u : R →+* B) (v : S →+* D) (g : B →+* D)
  (e : letI := f.toAlgebra
       letI := u.toAlgebra
       S ⊗[R] B ≃+* D)
  (he : letI := f.toAlgebra
        letI := u.toAlgebra
        ∀ s b, e (s ⊗ₜ[R] b) = v s * g b)

/-- Move the new scalar ring to the left and recover linearity of the
comparison over that ring. -/
def tensorComparison :
    letI := f.toAlgebra
    letI := u.toAlgebra
    letI := g.toAlgebra
    B ⊗[R] S ≃ₐ[B] D := by
  letI := f.toAlgebra
  letI := u.toAlgebra
  letI := g.toAlgebra
  refine AlgEquiv.ofCommutes ((Algebra.TensorProduct.comm R B S).toRingEquiv.trans e) ?_
  intro b
  change e ((1 : S) ⊗ₜ[R] b) = g b
  rw [he, map_one, one_mul]

theorem tensorComparison_tmul (b : B) (s : S) :
    letI := f.toAlgebra
    letI := u.toAlgebra
    letI := g.toAlgebra
    tensorComparison f u v g e he (b ⊗ₜ[R] s) = v s * g b := by
  let := f.toAlgebra
  let := u.toAlgebra
  let := g.toAlgebra
  exact he s b

/-- A basis after base change along the square of ring maps. -/
def tensorBasis (b : @Module.Basis ι R S _ _ f.toAlgebra.toModule) :
    @Module.Basis ι B D _ _ g.toAlgebra.toModule :=
  letI := f.toAlgebra
  letI := u.toAlgebra
  letI := g.toAlgebra
  (b.baseChange B).map (tensorComparison f u v g e he).toLinearEquiv

@[simp] theorem tensorBasis_apply (b : @Module.Basis ι R S _ _ f.toAlgebra.toModule) (i : ι) :
    tensorBasis f u v g e he b i = v (b i) := by
  let := f.toAlgebra
  let := u.toAlgebra
  let := g.toAlgebra
  rw [tensorBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply]
  exact (tensorComparison_tmul f u v g e he 1 (b i)).trans (by rw [map_one, mul_one])

end RingHom
