/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Algebra.Pi
import TauCeti.RingTheory.Flat.Reduced.PerfectField
import TauCeti.RingTheory.LocalRing.ResidueField.CommonOverfield
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.RingHom.VCover.FiniteFamily
import TauCeti.RingTheory.RingHom.VCover.PerfectRefinement

/-!
# Perfect fields and v-covers

Let `A` be a ring in which `p = 0`, for a prime number `p`, and let `A → B k` be a finite family of
ring homomorphisms. This file relates descent along such a family to perfect fields.

* If `A` is perfect, the rings `B k` are reduced and the family is jointly a v-cover, elements
  `t k ∈ P ⊗[A] B k` for a flat `A`-module `P` come from a unique element of `P` as soon as `t k`
  and `t l` have the same image in `P ⊗[A] K` for all homomorphisms over `A` from `B k` and `B l` to
  a perfect field `K`. So the condition of `RingHom.IsVCover.existsUnique_forall_tmul_one_eq` on
  `B k ⊗[A] B l` can be checked at perfect fields.
* If the family is jointly surjective on prime spectra, a homomorphism from `A` to a field of
  characteristic `p` extends to some member of the family after an extension of the field, which can
  be taken perfect.

## Main results

* `RingHom.exists_perfectField_comp_eq`: extension of homomorphisms to fields.
* `RingHom.IsVCover.existsUnique_forall_tmul_one_eq_of_perfectField`: descent of elements, with
  compatibility at perfect fields.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 2 and Theorem 4.1 (i), in degree zero.
-/

public section

open TensorProduct

universe u

variable (p : ℕ) [Fact p.Prime]

/-- Let `f k : A →+* B k` be a finite family which is jointly surjective on prime spectra, for
instance jointly a v-cover, and `φ : A →+* K` a homomorphism to a field of characteristic `p`. There
are a perfect field `L` over `K` and an index `k` such that `A → K → L` extends to `B k`. -/
theorem RingHom.exists_perfectField_comp_eq {A : Type u} [CommRing A] {ι : Type} [_root_.Finite ι]
    {B : ι → Type u} [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k}
    (hf : Function.Surjective (PrimeSpectrum.comap (RingHom.pi f)))
    {K : Type u} [Field K] [CharP K p] (φ : A →+* K) :
    ∃ (k : ι) (L : Type u) (_ : Field L) (_ : CharP L p) (_ : PerfectRing L p) (i : K →+* L)
      (ψ : B k →+* L), ψ.comp (f k) = i.comp φ := by
  obtain ⟨𝔮, h𝔮⟩ := hf ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  obtain ⟨Ω, _, i, j, hij⟩ := RingHom.exists_comp_eq_comp_of_ker_eq φ
    ((algebraMap _ 𝔮.asIdeal.ResidueField).comp (RingHom.pi f)) <| by
      rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
      exact congrArg PrimeSpectrum.asIdeal h𝔮.symm
  have : CharP Ω p := charP_of_injective_ringHom i.injective p
  obtain ⟨L, _, _, _, l, -⟩ :=
    (⊥ : Ideal Ω).exists_ringHom_perfectField_ker_eq (CharP.cast_eq_zero Ω p)
  -- A map from the finite product to a field factors through one of the factors.
  let χ : (∀ k, B k) →+* L := (l.comp j).comp (algebraMap _ 𝔮.asIdeal.ResidueField)
  obtain ⟨k, ψ, hψ⟩ := AlgHom.exists_eq_comp_piEvalAlgHom χ.toNatAlgHom
  refine ⟨k, L, ‹_›, ‹_›, ‹_›, l.comp i, ψ, ?_⟩
  rw [RingHom.comp_assoc, hij]
  ext a
  exact congr($hψ fun k ↦ f k a).symm

namespace RingHom.IsVCover

/-- `RingHom.IsVCover.existsUnique_forall_tmul_one_eq_of_perfectField` for perfect rings `B k`. In
this case the rings `B k ⊗[A] B l` are perfect, hence reduced. -/
private theorem existsUnique_forall_tmul_one_eq_of_perfectRing {A : Type u}
    [CommRing A] [PerfectRing A p] (hA : (p : A) = 0) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, PerfectRing (B k) p] [∀ k, Algebra A (B k)]
    (hB : (RingHom.pi fun k ↦ algebraMap A (B k)).IsVCover) {P : Type*} [AddCommGroup P]
    [Module A P] [Module.Flat A P] (t : ∀ k, P ⊗[A] B k)
    (ht : ∀ (k l : ι) (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra A K]
      (g : B k →ₐ[A] K) (g' : B l →ₐ[A] K),
      g.toLinearMap.lTensor P (t k) = g'.toLinearMap.lTensor P (t l)) :
    ∃! x : P, ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
  have h₀ {S : Type u} [CommRing S] [Algebra A S] : (p : S) = 0 := by
    rw [← map_natCast (algebraMap A S), hA, map_zero]
  have (k : ι) : IsReduced (B k) := TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero h₀
  refine hB.existsUnique_forall_tmul_one_eq p t fun k l ↦ ?_
  have : IsReduced (B k ⊗[A] B l) := by
    cases subsingleton_or_nontrivial A
    · have := RingHom.codomain_trivial (algebraMap A (B k ⊗[A] B l))
      infer_instance
    · have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hA
      exact TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero (p := p) h₀
  refine (TensorProduct.comm A P (B k ⊗[A] B l)).injective <|
    Module.Flat.eq_of_forall_perfectField_one_tmul_eq p (A := B k ⊗[A] B l) h₀ fun K _ _ _ _ ↦ ?_
  -- For a field `K` over `B k ⊗[A] B l`, this is the hypothesis for the maps `B k → K`, `B l → K`.
  let := Algebra.compHom K (algebraMap A (B k ⊗[A] B l))
  have : IsScalarTower A (B k ⊗[A] B l) K := .of_algebraMap_eq' rfl
  let q : B k ⊗[A] B l →ₐ[A] K := IsScalarTower.toAlgHom A _ K
  have hq (z : P ⊗[A] (B k ⊗[A] B l)) : AlgebraTensorModule.cancelBaseChange A (B k ⊗[A] B l) K K P
      (1 ⊗ₜ TensorProduct.comm A P _ z) = TensorProduct.comm A P K (q.toLinearMap.lTensor P z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x b => simp [q, Algebra.smul_def]
    | add z w hz hw => simp only [map_add, tmul_add, hz, hw]
  refine (AlgebraTensorModule.cancelBaseChange A (B k ⊗[A] B l) K K P).injective ?_
  rw [hq, hq, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  exact congrArg _ (ht k l K (q.comp Algebra.TensorProduct.includeLeft)
    (q.comp Algebra.TensorProduct.includeRight))

/-- **Descent of elements, with compatibility at perfect fields.** Let `A` be a perfect ring in
which `p = 0`, `A → B k` a finite family of homomorphisms to reduced rings which is jointly a
v-cover, and `P` a flat `A`-module. A family of elements `t k` of `P ⊗[A] B k` comes from a unique
element of `P` if for all `k` and `l`, all perfect fields `K` over `A` and all `A`-algebra
homomorphisms `B k → K` and `B l → K`, the images of `t k` and `t l` in `P ⊗[A] K` are equal. -/
theorem existsUnique_forall_tmul_one_eq_of_perfectField {A : Type u}
    [CommRing A] [PerfectRing A p] (hA : (p : A) = 0) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, IsReduced (B k)] [∀ k, Algebra A (B k)]
    (hB : (RingHom.pi fun k ↦ algebraMap A (B k)).IsVCover) {P : Type*} [AddCommGroup P]
    [Module A P] [Module.Flat A P] (t : ∀ k, P ⊗[A] B k)
    (ht : ∀ (k l : ι) (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra A K]
      (g : B k →ₐ[A] K) (g' : B l →ₐ[A] K),
      g.toLinearMap.lTensor P (t k) = g'.toLinearMap.lTensor P (t l)) :
    ∃! x : P, ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
  -- Pass to the perfections `C k` of the `B k`.
  obtain ⟨C, _, _, j, _, hC⟩ := hB.exists_perfectRing_isPRadical p fun k ↦ by
    rw [← map_natCast (algebraMap A (B k)), hA, map_zero]
  let (k : ι) : Algebra A (C k) := ((j k).comp (algebraMap A (B k))).toAlgebra
  let j' (k : ι) : B k →ₐ[A] C k := { j k with commutes' := fun _ ↦ rfl }
  -- As `B k` is reduced and `P` is flat, `P ⊗[A] B k` embeds into `P ⊗[A] C k`.
  have hj (k : ι) : Function.Injective ((j' k).toLinearMap.lTensor P) := by
    refine Module.Flat.lTensor_preserves_injective_linearMap _ ((injective_iff_map_eq_zero (j k)).2
      fun x hx ↦ IsReduced.eq_zero _ ?_)
    rw [← mem_nilradical, ← pNilradical_eq_nilradical (Fact.out : p.Prime).one_lt]
    exact IsPRadical.ker_le (j k) p hx
  refine (existsUnique_congr fun x ↦ forall_congr' fun k ↦ ?_).1
    (existsUnique_forall_tmul_one_eq_of_perfectRing p hA hC (P := P)
      (fun k ↦ (j' k).toLinearMap.lTensor P (t k)) fun k l K _ _ _ _ g g' ↦ ?_)
  · rw [← (hj k).eq_iff]
    simp
  · rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    exact ht k l K (g.comp (j' k)) (g'.comp (j' l))

end RingHom.IsVCover
