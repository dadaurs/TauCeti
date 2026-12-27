/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGrMap
public import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Flat base change of the Nygaard filtration

For a flat algebra B over A, suppose the relative Frobenius from the
ordinary tensor product is an isomorphism. Then extension of ideals
commutes with forming the Nygaard filtration. The proof also works with
an arbitrary endomorphism in place of Frobenius. This is an algebraic
base change statement and assumes no completion on either side.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]

local notation "ι" => algebraMap A B

private theorem map_comap_of_equiv {T : Type*} [CommRing T] [Algebra A T]
    (f : T →+* B) (ψ : B →+* B) (e : B ⊗[A] T ≃+* B)
    (he : ∀ b t, e (b ⊗ₜ[A] t) = ψ b * f t) (I : Ideal T) :
    (I.comap (algebraMap A T)).map ι = (I.map f).comap ψ := by
  let L := (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] T).toRingHom
  let R := (Algebra.TensorProduct.includeRight : T →ₐ[A] B ⊗[A] T).toRingHom
  have hL : e.toRingHom.comp L = ψ := by
    apply RingHom.ext
    intro b
    change e (b ⊗ₜ[A] 1) = ψ b
    rw [he, map_one, mul_one]
  have hR : e.toRingHom.comp R = f := by
    apply RingHom.ext
    intro t
    change e (1 ⊗ₜ[A] t) = f t
    rw [he, map_one, one_mul]
  rw [Ideal.map_comap_algebraMap_eq_of_flat, ← hR, ← hL, ← comap_comap, ← Ideal.map_map,
    Ideal.comap_map_of_bijective _ e.bijective]
  rfl

variable {φ : A →+* A} {ψ : B →+* B}

/-- A base change square for the endomorphisms. The second copy of A
in the tensor product uses the algebra structure via φ. -/
@[expose] def IsFrobeniusPushout (φ : A →+* A) (ψ : B →+* B) : Prop :=
  letI := φ.toAlgebra
  letI : Module A A := @Algebra.toModule A A _ _ φ.toAlgebra
  ∃ e : B ⊗[A] A ≃+* B, ∀ b a, e (b ⊗ₜ[A] a) = ψ b * ι a

variable (h : IsFrobeniusPushout φ ψ)

include h

/-- Pulling the filtration back along a flat relative Frobenius square
is extension of each ideal. -/
theorem map_fil_of_flat (I : Ideal A) (n : ℕ) :
    (fil φ I n).map ι = fil ψ (I.map ι) n := by
  obtain ⟨e, he⟩ := h
  rw [fil_def, fil_def, ← Ideal.map_pow]
  exact @map_comap_of_equiv A B _ _ _ _ A _ φ.toAlgebra ι ψ e he (I ^ n)

/-- The canonical map on a step of the Nygaard filtration is an
isomorphism after ordinary extension of scalars. -/
def filBaseChange (I : Ideal A) (n : ℕ) :
    B ⊗[A] fil φ I n ≃ₗ[B] fil ψ (I.map ι) n :=
  (LinearEquiv.ofBijective _ (Ideal.liftBaseChange_idealMap_bijective B (fil φ I n))).trans
    (LinearEquiv.ofEq _ _ (map_fil_of_flat h I n))

theorem filBaseChange_tmul (I : Ideal A) (n : ℕ) (b : B) (x : fil φ I n) :
    (filBaseChange h I n (b ⊗ₜ[A] x) : B) = b * ι x := by
  simp [filBaseChange]

omit [Module.Flat A B] h in
private theorem square_aux {T : Type*} [CommRing T] [Algebra A T]
    (f : T →+* B) (ψ : B →+* B) (e : B ⊗[A] T ≃+* B)
    (he : ∀ b t, e (b ⊗ₜ[A] t) = ψ b * f t) :
    ψ.comp ι = f.comp (algebraMap A T) := by
  apply RingHom.ext
  intro a
  have H := congrArg e (TensorProduct.smul_tmul a (1 : B) (1 : T))
  simpa only [RingHom.comp_apply, he, Algebra.smul_def, mul_one, map_one, one_mul] using H

omit [Module.Flat A B] in
/-- The relative Frobenius formula implies equivariance of the structural map. -/
theorem IsFrobeniusPushout.commutes : (ι).comp φ = ψ.comp ι := by
  obtain ⟨e, he⟩ := h
  exact (@square_aux A B _ _ _ A _ φ.toAlgebra ι ψ e he).symm

omit [Module.Flat A B] h in
/-- The identity endomorphisms give the usual flat extension of ideal powers. -/
theorem isFrobeniusPushout_id (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    IsFrobeniusPushout (RingHom.id A) (RingHom.id B) := by
  exact ⟨(Algebra.TensorProduct.rid A B B).toRingEquiv, fun b a ↦ by
    simp [Algebra.smul_def, mul_comm]⟩

end TauCeti.Prismatic.Nygaard
