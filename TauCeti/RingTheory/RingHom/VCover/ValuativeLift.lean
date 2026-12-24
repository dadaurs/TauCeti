/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RingHom.VCover

/-!
# Valuative lifts of a homomorphism to a valuation domain

Let `f : A →+* B` be a ring homomorphism. A homomorphism `φ` from `A` to a valuation domain `V`
*lifts valuatively* along `f` if there are an injective local homomorphism `e : V →+* W` to another
valuation domain and `ψ : B →+* W` with `ψ ∘ f = e ∘ φ`. This is the condition that a v-cover
imposes on every `φ` (`RingHom.isVCover_iff_forall_hasValuativeLift`), as a property of a single
`φ`. It passes along commutative squares of rings and to pushouts of rings.

## Main definitions

* `RingHom.HasValuativeLift`: a homomorphism to a valuation domain lifts along a ring
  homomorphism after an injective local homomorphism of valuation domains.

## Main results

* `RingHom.HasValuativeLift.of_comp_eq`: a valuative lift along `f` gives one along every `f'`
  with a commutative square to `f`.
* `RingHom.HasValuativeLift.of_isPushout`, `RingHom.HasValuativeLift.tensorProduct`: valuative
  lifts pass to pushouts and base changes.
* `RingHom.isVCover_iff_forall_hasValuativeLift`: a homomorphism is a v-cover if and only if every
  homomorphism to a valuation domain lifts valuatively along it.

## References

* D. Rydh, *Submersions and effective descent of étale morphisms*, Bull. Soc. Math. France 138
  (2010), Definition 2.2 and Theorem 2.8.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1 and Remark 2.2.
-/

public section

universe u

open TensorProduct

namespace RingHom

section HasValuativeLift

variable {A B : Type*} [CommRing A] [CommRing B] {V : Type u} [CommRing V]

/-- A homomorphism `φ : A →+* V` *lifts valuatively* along `f : A →+* B` if there are a
valuation domain `W`, an injective local homomorphism `e : V →+* W` and `ψ : B →+* W` with
`ψ ∘ f = e ∘ φ`. A homomorphism is a v-cover when every homomorphism to a valuation domain
lifts valuatively along it. -/
def HasValuativeLift (f : A →+* B) (φ : A →+* V) : Prop :=
  ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (e : V →+* W)
    (ψ : B →+* W), Function.Injective e ∧ IsLocalHom e ∧ ψ.comp f = e.comp φ

/-- Unfolding `RingHom.HasValuativeLift`. -/
theorem hasValuativeLift_iff (f : A →+* B) (φ : A →+* V) :
    f.HasValuativeLift φ ↔
      ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (e : V →+* W)
        (ψ : B →+* W), Function.Injective e ∧ IsLocalHom e ∧ ψ.comp f = e.comp φ :=
  Iff.rfl

/-- If `φ` lifts valuatively along `f`, then its restriction along `g` lifts valuatively along
any `f'` forming a commutative square with `f` over `g`. -/
theorem HasValuativeLift.of_comp_eq {A' B' : Type*} [CommRing A'] [CommRing B'] {f : A →+* B}
    {φ : A →+* V} (h : f.HasValuativeLift φ) {f' : A' →+* B'} {g : A' →+* A} (u : B' →+* B)
    (hu : u.comp f' = f.comp g) : f'.HasValuativeLift (φ.comp g) := by
  obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := h
  exact ⟨W, i₁, i₂, i₃, e, ψ.comp u, he, he', by
    rw [RingHom.comp_assoc, hu, ← RingHom.comp_assoc, hψ, RingHom.comp_assoc]⟩

/-- Valuative lifts pass to pushouts: a homomorphism out of `S` lifts valuatively along
`S →+* S'` if its restriction to `R` lifts valuatively along `R →+* R'`, for a pushout square
of rings `R`, `S`, `R'`, `S'`. -/
theorem HasValuativeLift.of_isPushout (R S R' S' : Type*) [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S']
    [Algebra R' S'] [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S']
    {φ : S →+* V} (h : (algebraMap R R').HasValuativeLift (φ.comp (algebraMap R S))) :
    (algebraMap S S').HasValuativeLift φ := by
  obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := h
  let _ : Algebra R W := ((e.comp φ).comp (algebraMap R S)).toAlgebra
  let F : S →ₐ[R] W := { e.comp φ with commutes' := fun _ ↦ rfl }
  let G : R' →ₐ[R] W := { ψ with commutes' := fun r ↦ congr($hψ r) }
  refine ⟨W, i₁, i₂, i₃, e, (Algebra.pushoutDesc S' F G fun _ _ ↦ mul_comm _ _).toRingHom, he,
    he', ?_⟩
  ext x
  exact Algebra.pushoutDesc_left S' F G (fun _ _ ↦ mul_comm _ _) x

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Valuative lifts pass to base changes: a homomorphism out of `S` lifts valuatively along
`S →+* S ⊗[R] T` if its restriction to `R` lifts valuatively along `R →+* T`. -/
theorem HasValuativeLift.tensorProduct {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] {φ : S →+* V}
    (h : (algebraMap R T).HasValuativeLift (φ.comp (algebraMap R S))) :
    (algebraMap S (S ⊗[R] T)).HasValuativeLift φ :=
  .of_isPushout R S T (S ⊗[R] T) h

end HasValuativeLift

/-- A homomorphism is a v-cover if and only if every homomorphism to a valuation domain lifts
valuatively along it. -/
theorem isVCover_iff_forall_hasValuativeLift {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) : f.IsVCover ↔ ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
      (φ : A →+* V), f.HasValuativeLift φ :=
  isVCover_iff f

end RingHom
