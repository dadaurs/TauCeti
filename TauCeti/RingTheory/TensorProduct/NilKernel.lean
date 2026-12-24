/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.TensorProduct.Maps

import TauCeti.RingTheory.Spectrum.Prime.TensorProduct

/-!
# Kernels of base changes of jointly surjective families

Let `S i` be a family of `R`-algebras such that every prime ideal of `R` is the contraction of a
prime ideal of some `S i`; geometrically, the morphism `∐ Spec (S i) → Spec R` is surjective. Then
it is universally surjective, so an element of a base change `R ⊗[A] B` which vanishes in all
`S i ⊗[A] B` is nilpotent: `Algebra.TensorProduct.isNilpotent_of_forall_map_eq_zero`.
-/

public section

open PrimeSpectrum TensorProduct

namespace Algebra.TensorProduct

variable {A R B : Type*} [CommSemiring A] [CommRing R] [Algebra A R] [CommSemiring B]
  [Algebra A B]

/-- An element of `R ⊗[A] B` which vanishes in `S ⊗[A] B` vanishes in `(R ⊗[A] B) ⊗[R] S`. -/
private theorem algebraMap_eq_zero_of_map_eq_zero {S : Type*} [CommRing S] [Algebra A S]
    [Algebra R S] [IsScalarTower A R S] {c : R ⊗[A] B}
    (hc : map ((Algebra.ofId R S).restrictScalars A) (AlgHom.id A B) c = 0) :
    algebraMap (R ⊗[A] B) ((R ⊗[A] B) ⊗[R] S) c = 0 := by
  let θ : S ⊗[A] B →ₐ[A] (R ⊗[A] B) ⊗[R] S := lift
    ((includeRight : S →ₐ[R] (R ⊗[A] B) ⊗[R] S).restrictScalars A)
    ((IsScalarTower.toAlgHom A (R ⊗[A] B) _).comp includeRight) fun _ _ ↦ .all _ _
  have hθ : θ.comp (map ((Algebra.ofId R S).restrictScalars A) (AlgHom.id A B)) =
      IsScalarTower.toAlgHom A (R ⊗[A] B) _ := by
    ext <;> simp [θ, Algebra.ofId_apply]
  simpa [hc] using (DFunLike.congr_fun hθ c).symm

/-- Let `S i` be `R`-algebras such that every prime ideal of `R` is the contraction of a prime ideal
of some `S i`. Then an element of `R ⊗[A] B` which vanishes in `S i ⊗[A] B` for all `i` is
nilpotent. -/
theorem isNilpotent_of_forall_map_eq_zero {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)]
    [∀ i, Algebra A (S i)] [∀ i, Algebra R (S i)] [∀ i, IsScalarTower A R (S i)]
    (hS : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (comap (algebraMap R (S i))))
    {c : R ⊗[A] B}
    (hc : ∀ i, map ((Algebra.ofId R (S i)).restrictScalars A) (AlgHom.id A B) c = 0) :
    IsNilpotent c := by
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro P (hP : P.IsPrime)
  obtain ⟨i, hi⟩ := hS (comap (algebraMap R (R ⊗[A] B)) ⟨P, hP⟩)
  rw [← Set.mem_preimage, ← range_comap_algebraMap_tensorProduct] at hi
  obtain ⟨Q, hQ⟩ := hi
  have hQP : Q.asIdeal.comap (algebraMap (R ⊗[A] B) ((R ⊗[A] B) ⊗[R] S i)) = P :=
    congrArg PrimeSpectrum.asIdeal hQ
  rw [← hQP, Ideal.mem_comap, algebraMap_eq_zero_of_map_eq_zero (hc i)]
  exact Q.asIdeal.zero_mem

end Algebra.TensorProduct
