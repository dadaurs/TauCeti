/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RingHom.VCover.ValuativeLift

import TauCeti.Algebra.Algebra.Pi

/-!
# Finite families which are jointly v-covers

Let `f i : A →+* B i` be a finite family of ring homomorphisms. The homomorphism `A →+* Π i, B i`
is a v-cover if and only if every homomorphism from `A` to a valuation domain lifts valuatively
along some `f i`. On spectra this is the condition that the morphisms `Spec (B i) → Spec A` are
jointly a v-cover, and `Spec (Π i, B i)` is their disjoint union. So statements on a single v-cover
apply to finite covering families, through the product ring.

Finiteness is needed. For the projections of `A = 𝔽₂ ^ ℕ` to its factors the homomorphism to the
product is the identity of `A`, which is a v-cover. But the quotient of `A` by the prime ideal of a
nonprincipal ultrafilter does not lift valuatively along any projection.

## Main results

* `RingHom.hasValuativeLift_pi_iff`: valuative lifts of a single homomorphism along the product.
* `RingHom.isVCover_pi_iff`: the criterion for v-covers.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1.
-/

public section

universe u

namespace RingHom

/-- For a finite family `f i : A →+* B i`, a homomorphism from `A` to a domain lifts valuatively
along `A →+* Π i, B i` if and only if it lifts valuatively along some `f i`. -/
theorem hasValuativeLift_pi_iff {ι A : Type*} [_root_.Finite ι] [CommRing A] {B : ι → Type*}
    [∀ i, CommRing (B i)] {f : ∀ i, A →+* B i} {V : Type u} [CommRing V] {φ : A →+* V} :
    (RingHom.pi f).HasValuativeLift φ ↔ ∃ i, (f i).HasValuativeLift φ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, h⟩ ↦ ?_⟩
  · obtain ⟨W, _, _, _, e, ψ, he, he', hψ⟩ := (hasValuativeLift_iff _ _).mp h
    -- `ψ` factors through one of the factors, since `W` is a domain.
    obtain ⟨i, ψ', h⟩ := AlgHom.exists_eq_comp_piEvalAlgHom ψ.toNatAlgHom
    refine ⟨i, (hasValuativeLift_iff _ _).mpr ⟨W, _, ‹_›, ‹_›, e, ψ', he, he', ?_⟩⟩
    rw [← hψ]
    ext a
    exact (congr($h fun i ↦ f i a)).symm
  · exact h.of_comp_eq (g := RingHom.id A) (Pi.evalRingHom B i) rfl

/-- A finite family of homomorphisms `f i : A →+* B i` is jointly a v-cover, that is, every
homomorphism from `A` to a valuation domain lifts valuatively along some `f i`, if and only if
`A →+* Π i, B i` is a v-cover. -/
theorem isVCover_pi_iff {ι A : Type u} [_root_.Finite ι] [CommRing A] {B : ι → Type u}
    [∀ i, CommRing (B i)] {f : ∀ i, A →+* B i} :
    (RingHom.pi f).IsVCover ↔ ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
      (φ : A →+* V), ∃ i, (f i).HasValuativeLift φ := by
  simp only [isVCover_iff_forall_hasValuativeLift, hasValuativeLift_pi_iff]

end RingHom
