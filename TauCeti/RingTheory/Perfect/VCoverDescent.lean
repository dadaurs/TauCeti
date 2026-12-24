/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import TauCeti.RingTheory.Flat.Amitsur.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.AlgebraicGeometry.Frobenius.PerfectUniversalHomeomorphism
import TauCeti.RingTheory.RingHom.VCoverEqualizer

/-!
# Functions on perfect rings descend along v-covers

Let `A` be a perfect ring in which `p = 0`, and let `A →+* B` be a v-cover with `B` reduced. Then
`A` is the equalizer of the two coprojections `B ⇉ B ⊗[A] B`: the map `A →+* B` is injective, and
its image is the set of all `b` with `b ⊗ 1 = 1 ⊗ b`. The same holds after tensoring with a flat
`A`-module `P`: the sequence `0 → P → P ⊗[A] B → P ⊗[A] (B ⊗[A] B)` is exact, so an `A`-linear
map `Q → P ⊗[A] B` equalized by the two coprojections factors uniquely through `P`. This is
descent of morphisms of vector bundles along a v-cover of perfect rings; no flatness of `B` over
`A` is assumed.

The equalizer `E` of `B ⇉ B ⊗[A] B` is a subring of `B`, hence reduced. For every v-cover
`Spec E → Spec A` is a universal homeomorphism: `A →+* E` is integral, surjective on spectra, and
ring homomorphisms from `E` to a field are determined by their restriction to `A`. A universal
homeomorphism from the spectrum of a reduced ring onto the spectrum of a perfect ring is an
isomorphism, so `A →+* E` is bijective.

Reducedness of `B` is used only to know that `E` is reduced, and no reducedness or perfectness of
`B ⊗[A] B` is needed. In the application `B` is perfect, hence reduced.

## Main results

Throughout `h : (algebraMap A B).IsVCover`, `A` is perfect with `p = 0` and `B` is reduced.

* `RingHom.IsVCover.bijective_algebraMap_equalizer_of_perfectRing`: `A →+* E` is bijective.
* `RingHom.IsVCover.injective_algebraMap_of_perfectRing`: `A →+* B` is injective.
* `RingHom.IsVCover.equalizer_includeLeft_includeRight_eq_bot`: the equalizer of
  `B ⇉ B ⊗[A] B` is the image of `A`.
* `RingHom.IsVCover.isEffective_of_perfectRing`: the sequence `A → B → B ⊗[A] B`, with second map
  `b ↦ b ⊗ 1 - 1 ⊗ b`, is exact.
* `RingHom.IsVCover.injective_mk_flip_one_of_perfectRing` and
  `RingHom.IsVCover.exact_mk_flip_one_lTensor_includeLeftSubRight`: for a flat `A`-module `P`, the
  sequence `0 → P → P ⊗[A] B → P ⊗[A] (B ⊗[A] B)` is exact.
* `RingHom.IsVCover.exact_mk_one_amitsur_d₀_of_perfectRing`: the same exactness for the Amitsur
  sequence `P → B ⊗[A] P → B ⊗[A] (B ⊗[A] P)`, the form in which faithfully flat descent is stated
  (`Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one`).
* `RingHom.IsVCover.existsUnique_mk_flip_one_comp_eq`: a linear map `Q → P ⊗[A] B` equalized by
  the two coprojections factors uniquely through `P → P ⊗[A] B`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
-/

public section

universe u

open TensorProduct

namespace RingHom.IsVCover

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime]
  [PerfectRing A p] [IsReduced B]

/-- Let `A` be a perfect ring in which `p = 0` and `A →+* B` a v-cover with `B` reduced. Then
`A` maps bijectively onto the equalizer of the two coprojections `B ⇉ B ⊗[A] B`. -/
theorem bijective_algebraMap_equalizer_of_perfectRing (h : (algebraMap A B).IsVCover)
    (hA : (p : A) = 0) :
    Function.Bijective (algebraMap A (AlgHom.equalizer
      (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)
      Algebra.TensorProduct.includeRight)) := by
  let E := AlgHom.equalizer (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)
    Algebra.TensorProduct.includeRight
  have : IsReduced E := isReduced_of_injective (algebraMap E B) Subtype.val_injective
  have hint : Algebra.IsIntegral A E := h.isIntegral_of_le_equalizer le_rfl
  -- `Spec E → Spec A` is a universal homeomorphism onto the spectrum of a perfect ring.
  have : TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A E))) :=
    (TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.SpecMap_iff _).2
      ⟨algebraMap_isIntegral_iff.2 hint,
        fun K _ ↦ h.comp_algebraMap_injective_of_le_equalizer le_rfl K,
        h.comap_algebraMap_subalgebra_surjective E⟩
  exact TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.bijective_of_perfectRing
    (CommRingCat.ofHom (algebraMap A E)) p hA

/-- A v-cover from a perfect ring in which `p = 0` to a reduced ring is injective. -/
theorem injective_algebraMap_of_perfectRing (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) :
    Function.Injective (algebraMap A B) := fun _ _ hxy ↦
  (h.bijective_algebraMap_equalizer_of_perfectRing p hA).1 (Subtype.ext hxy)

/-- Let `A` be a perfect ring in which `p = 0` and `A →+* B` a v-cover with `B` reduced. Then
every `b : B` with `b ⊗ 1 = 1 ⊗ b` in `B ⊗[A] B` comes from `A`. -/
theorem exists_algebraMap_eq_of_tmul_one_eq_one_tmul (h : (algebraMap A B).IsVCover)
    (hA : (p : A) = 0) {b : B} (hb : b ⊗ₜ[A] (1 : B) = 1 ⊗ₜ b) : ∃ a, algebraMap A B a = b := by
  obtain ⟨a, ha⟩ := (h.bijective_algebraMap_equalizer_of_perfectRing p hA).2 ⟨b, hb⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- Let `A` be a perfect ring in which `p = 0` and `A →+* B` a v-cover with `B` reduced. Then
the equalizer of the two coprojections `B ⇉ B ⊗[A] B` is the image of `A`. -/
theorem equalizer_includeLeft_includeRight_eq_bot (h : (algebraMap A B).IsVCover)
    (hA : (p : A) = 0) :
    AlgHom.equalizer (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)
      Algebra.TensorProduct.includeRight = ⊥ :=
  eq_bot_iff.2 fun _ hb ↦
    Algebra.mem_bot.2 (h.exists_algebraMap_eq_of_tmul_one_eq_one_tmul p hA hb)

/-- Let `A` be a perfect ring in which `p = 0` and `A →+* B` a v-cover with `B` reduced. Then
the sequence `A → B → B ⊗[A] B`, with second map `b ↦ b ⊗ 1 - 1 ⊗ b`, is exact. -/
theorem isEffective_of_perfectRing (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) :
    Algebra.IsEffective A B := fun _ ↦
  ⟨fun hb ↦ h.exists_algebraMap_eq_of_tmul_one_eq_one_tmul p hA (sub_eq_zero.mp hb),
    Algebra.TensorProduct.includeLeftSubRight_zero_of_mem_range⟩

section Module

variable (P : Type*) [AddCommGroup P] [Module A P] [Module.Flat A P]

/-- Let `A` be a perfect ring in which `p = 0`, `A →+* B` a v-cover with `B` reduced, and `P` a
flat `A`-module. Then `x ↦ x ⊗ 1 : P → P ⊗[A] B` is injective. -/
theorem injective_mk_flip_one_of_perfectRing (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) :
    Function.Injective ((TensorProduct.mk A P B).flip 1) := by
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := P) (Algebra.linearMap A B)
    (h.injective_algebraMap_of_perfectRing p hA)
  intro x y hxy
  exact (TensorProduct.rid A P).symm.injective (hinj (by simpa using hxy))

/-- Let `A` be a perfect ring in which `p = 0`, `A →+* B` a v-cover with `B` reduced, and `P` a
flat `A`-module. Then the sequence `P → P ⊗[A] B → P ⊗[A] (B ⊗[A] B)`, with maps `x ↦ x ⊗ 1` and
`x ⊗ b ↦ x ⊗ (b ⊗ 1 - 1 ⊗ b)`, is exact. -/
theorem exact_mk_flip_one_lTensor_includeLeftSubRight (h : (algebraMap A B).IsVCover)
    (hA : (p : A) = 0) :
    Function.Exact ((TensorProduct.mk A P B).flip 1)
      ((Algebra.TensorProduct.includeLeftSubRight A B).lTensor P) := fun y ↦
  (Module.Flat.lTensor_exact P (h.isEffective_of_perfectRing p hA) y).trans
    ⟨fun ⟨x, hx⟩ ↦ ⟨TensorProduct.rid A P x, by
      obtain ⟨x, rfl⟩ := (TensorProduct.rid A P).symm.surjective x
      simpa using hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x ⊗ₜ 1, by simpa using hx⟩⟩

/-- Let `A` be a perfect ring in which `p = 0`, `A →+* B` a v-cover with `B` reduced, and `P` a
flat `A`-module. Then the Amitsur sequence `P → B ⊗[A] P → B ⊗[A] (B ⊗[A] P)`, with maps
`x ↦ 1 ⊗ x` and `b ⊗ x ↦ b ⊗ (1 ⊗ x) - 1 ⊗ (b ⊗ x)`, is exact. This is
`RingHom.IsVCover.exact_mk_flip_one_lTensor_includeLeftSubRight` with the tensor factors
reordered, in the form of `Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one`. -/
theorem exact_mk_one_amitsur_d₀_of_perfectRing (h : (algebraMap A B).IsVCover)
    (hA : (p : A) = 0) :
    Function.Exact (TensorProduct.mk A B P 1) (TauCeti.Amitsur.d₀ B P) := by
  refine LinearMap.exact_of_comp_of_mem_range (TauCeti.Amitsur.d₀_comp_mk_one B P) fun y hy ↦ ?_
  -- `θ` reorders `B ⊗ (B ⊗ P)` as `P ⊗ (B ⊗ B)`.
  let θ : B ⊗[A] (B ⊗[A] P) ≃ₗ[A] P ⊗[A] (B ⊗[A] B) :=
    (TensorProduct.assoc A B B P).symm ≪≫ₗ TensorProduct.comm A (B ⊗[A] B) P
  have hθ : θ.toLinearMap ∘ₗ TauCeti.Amitsur.d₀ B P =
      (Algebra.TensorProduct.includeLeftSubRight A B).lTensor P ∘ₗ
        (TensorProduct.comm A B P).toLinearMap :=
    TensorProduct.ext' fun b x ↦ by
      simp [θ, tmul_sub, Algebra.TensorProduct.includeLeftSubRight_apply]
  obtain ⟨x, hx⟩ := (h.exact_mk_flip_one_lTensor_includeLeftSubRight p P hA _).1
    (congr($hθ y).symm.trans (congrArg θ hy |>.trans (map_zero θ)))
  exact ⟨x, (TensorProduct.comm A B P).injective hx⟩

/-- Let `A` be a perfect ring in which `p = 0`, `A →+* B` a v-cover with `B` reduced, and `P` a
flat `A`-module. An element of `P ⊗[A] B` has the same image under the two coprojections
`P ⊗[A] B ⇉ P ⊗[A] (B ⊗[A] B)` exactly when it is of the form `x ⊗ 1`. -/
theorem lTensor_includeLeft_eq_lTensor_includeRight_iff (h : (algebraMap A B).IsVCover)
    (hA : (p : A) = 0) {y : P ⊗[A] B} :
    (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toLinearMap.lTensor P y =
        (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toLinearMap.lTensor P y ↔
      ∃ x : P, x ⊗ₜ[A] (1 : B) = y := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.lTensor_sub]
  exact h.exact_mk_flip_one_lTensor_includeLeftSubRight p P hA y

/-- Let `A` be a perfect ring in which `p = 0`, `A →+* B` a v-cover with `B` reduced, and `P` a
flat `A`-module. An `A`-linear map `g : Q → P ⊗[A] B` that is equalized by the two coprojections
`P ⊗[A] B ⇉ P ⊗[A] (B ⊗[A] B)` factors uniquely through `x ↦ x ⊗ 1 : P → P ⊗[A] B`. -/
theorem existsUnique_mk_flip_one_comp_eq (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0)
    {Q : Type*} [AddCommMonoid Q] [Module A Q] (g : Q →ₗ[A] P ⊗[A] B)
    (hg : (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toLinearMap.lTensor P ∘ₗ g =
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toLinearMap.lTensor P ∘ₗ g) :
    ∃! f : Q →ₗ[A] P, (TensorProduct.mk A P B).flip 1 ∘ₗ f = g := by
  have hinj := h.injective_mk_flip_one_of_perfectRing p P hA
  have hrange (q : Q) : g q ∈ LinearMap.range ((TensorProduct.mk A P B).flip 1) :=
    (h.lTensor_includeLeft_eq_lTensor_includeRight_iff p P hA).1 congr($hg q)
  let e := LinearEquiv.ofInjective _ hinj
  have he (q : Q) : (e (e.symm ⟨g q, hrange q⟩) : P ⊗[A] B) = g q :=
    congrArg Subtype.val (e.apply_symm_apply ⟨g q, hrange q⟩)
  refine ⟨e.symm.toLinearMap ∘ₗ g.codRestrict _ hrange, LinearMap.ext he, ?_⟩
  rintro f rfl
  exact LinearMap.ext fun q ↦ hinj (he q).symm

end Module

end RingHom.IsVCover
