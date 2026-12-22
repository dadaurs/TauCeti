/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The equalizer of a v-cover

Let `A →+* B` be a v-cover of rings and let `E` be the equalizer of the two coprojections
`B ⇉ B ⊗[A] B`: the `A`-subalgebra of all `e` with `e ⊗ 1 = 1 ⊗ e`. Then `A →+* E` is integral,
surjective on prime spectra, and two ring homomorphisms from `E` to a field that agree on `A` are
equal. So `Spec E → Spec A` is a universal homeomorphism. There is no hypothesis on the
characteristic, and all three statements hold for every subalgebra of `B` contained in `E`.

The argument rests on one observation: two ring homomorphisms out of `B` that agree on `A` agree
on `E`. Let `g : B →+* K` be a homomorphism to a field and `𝒪` a valuation subring of `K`
containing the image of `A`. The v-cover lifts `A →+* 𝒪` to `ψ : B →+* W` along an extension
`ε : 𝒪 →+* W` of valuation domains. In the fraction field of `W` the homomorphisms `ψ` and
`ε ∘ g` agree on `A`, hence on `E`. As `W` dominates `𝒪`, this places `g e` in `𝒪` and gives
`ψ e = ε (g e)` for `e` in `E`.

* Integrality: an element of `B` is integral over `A` as soon as its image in every residue field
  of `B` lies in every valuation subring containing the image of `A`.
* Spectra: every prime `𝔮` of `E` is the contraction of a prime of `B`. Choose a minimal prime
  under `𝔮`, which is contracted from a prime `𝔔₀` of `B`, and a valuation subring of the residue
  field of `𝔔₀` dominating the image of the localization of `E` at `𝔮`. The lift `ψ` then
  contracts the maximal ideal of `W` to a prime of `B` over `𝔮`.
* Fields: given `g₁ g₂ : E →+* K` agreeing on `A`, lift their kernels to primes of `B`. In a
  common field extension this extends `g₁` and `g₂` to homomorphisms out of `B` that agree on
  `A`, hence on `E`.

## Main results

* `Algebra.TensorProduct.apply_eq_apply_of_tmul_one_eq_one_tmul`: ring homomorphisms out of `B`
  agreeing on `A` agree on every `e` with `e ⊗ 1 = 1 ⊗ e`.
* `RingHom.IsVCover.exists_lift_eq_of_tmul_one_eq_one_tmul`: the valuative lift above.
* `IsIntegral.of_forall_mem_valuationSubring_residueField`: the valuative criterion for
  integrality of an element of an algebra.
* `RingHom.IsVCover.isIntegral_of_le_equalizer`: `A →+* E` is integral.
* `RingHom.IsVCover.comap_algebraMap_subalgebra_surjective`: `Spec E → Spec A` is surjective.
* `RingHom.IsVCover.comap_algebraMap_surjective_of_le_equalizer`: `Spec B → Spec E` is
  surjective.
* `RingHom.IsVCover.comp_algebraMap_injective_of_le_equalizer`: ring homomorphisms from `E` to a
  field are determined by their restriction to `A`.
-/

public section

universe u v w

open IsLocalRing TensorProduct

/-- Ring homomorphisms `g₁ g₂ : B →+* T` that agree on `A` take the same value at every `e` with
`e ⊗ 1 = 1 ⊗ e` in `B ⊗[A] B`: together they factor through `B ⊗[A] B`. -/
theorem Algebra.TensorProduct.apply_eq_apply_of_tmul_one_eq_one_tmul {A B T : Type*}
    [CommSemiring A] [Semiring B] [Algebra A B] [CommSemiring T] {g₁ g₂ : B →+* T}
    (h : g₁.comp (algebraMap A B) = g₂.comp (algebraMap A B)) {e : B}
    (he : e ⊗ₜ[A] (1 : B) = 1 ⊗ₜ e) : g₁ e = g₂ e := by
  simpa using congrArg (Algebra.TensorProduct.liftRingHom g₁ g₂ h) he

/-- Ring homomorphisms `f₁ : R →+* K₁` and `f₂ : R →+* K₂` to fields with the same kernel become
equal in a common field extension of `K₁` and `K₂`. -/
theorem RingHom.exists_field_comp_eq_comp_of_ker_eq {R : Type*} {K₁ : Type v} {K₂ : Type w}
    [CommRing R] [Field K₁] [Field K₂] (f₁ : R →+* K₁) (f₂ : R →+* K₂)
    (h : RingHom.ker f₁ = RingHom.ker f₂) :
    ∃ (Ω : Type max v w) (_ : Field Ω) (j₁ : K₁ →+* Ω) (j₂ : K₂ →+* Ω),
      j₁.comp f₁ = j₂.comp f₂ := by
  algebraize [f₁, f₂]
  -- The zero ideal of `K₁` lifts to `K₁ ⊗[R] K₂`, which is therefore not the zero ring.
  have hmem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K₁) ∈
      Set.range (PrimeSpectrum.comap (algebraMap K₁ (K₁ ⊗[R] K₂))) := by
    rw [PrimeSpectrum.range_comap_algebraMap_tensorProduct]
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    simp only [PrimeSpectrum.comap_asIdeal, ← RingHom.ker_eq_comap_bot,
      RingHom.algebraMap_toAlgebra, h]
  obtain ⟨P, -⟩ := hmem
  have : Nontrivial (K₁ ⊗[R] K₂) := ⟨⟨0, 1, fun h01 ↦ P.isPrime.ne_top <|
    (Ideal.eq_top_iff_one _).mpr (h01 ▸ P.asIdeal.zero_mem)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K₁ ⊗[R] K₂)
  let := Ideal.Quotient.field m
  refine ⟨(K₁ ⊗[R] K₂) ⧸ m, inferInstance,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom, ?_⟩
  ext r
  simpa [RingHom.algebraMap_toAlgebra] using
    congrArg (Ideal.Quotient.mk m) (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := K₁)
      (B := K₂) r)

/-- The valuative criterion for integrality of an element: `b : B` is integral over `A` if, for
every prime `𝔔` of `B`, its image in the residue field of `𝔔` lies in every valuation subring
containing the image of `A`. -/
theorem IsIntegral.of_forall_mem_valuationSubring_residueField {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] {b : B}
    (H : ∀ (𝔔 : Ideal B) [𝔔.IsPrime] (𝒪 : ValuationSubring 𝔔.ResidueField),
      (∀ a, algebraMap A 𝔔.ResidueField a ∈ 𝒪) → algebraMap B 𝔔.ResidueField b ∈ 𝒪) :
    IsIntegral A b := by
  by_contra hb
  -- The values at `b` of the monic polynomials form a submonoid not containing zero.
  let M : Submonoid B :=
    { carrier := {x | ∃ f : Polynomial A, f.Monic ∧ Polynomial.aeval b f = x}
      one_mem' := ⟨1, Polynomial.monic_one, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f * g, hf.mul hg, by simp⟩ }
  have hM : Disjoint ((⊥ : Ideal B) : Set B) M := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨f, hf, rfl⟩
    exact hb ⟨f, hf, by simpa [Polynomial.aeval_def] using hx⟩
  obtain ⟨𝔔, _, -, hdisj⟩ := Ideal.exists_le_prime_disjoint ⊥ M hM
  -- So the image of `b` in the residue field of some prime `𝔔` is not integral over `A`.
  have hx : algebraMap B 𝔔.ResidueField b ∉ (integralClosure A 𝔔.ResidueField).toSubring := by
    rintro ⟨f, hf, hfx⟩
    rw [← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply,
      Ideal.algebraMap_residueField_eq_zero] at hfx
    exact Set.disjoint_left.mp hdisj hfx ⟨f, hf, rfl⟩
  have : IsIntegrallyClosedIn (integralClosure A 𝔔.ResidueField).toSubring 𝔔.ResidueField :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A 𝔔.ResidueField) 𝔔.ResidueField)
  obtain ⟨𝒪, h𝒪, hx𝒪⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  exact hx𝒪 (H 𝔔 𝒪 fun a ↦ h𝒪 (Subalgebra.algebraMap_mem _ a))

namespace RingHom.IsVCover

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Let `A →+* B` be a v-cover, `g : B →+* K` a homomorphism to a field and `𝒪` a valuation
subring of `K` containing the image of `A`. Then there are an extension `ε : 𝒪 →+* W` of valuation
domains and a homomorphism `ψ : B →+* W` such that every `e` with `e ⊗ 1 = 1 ⊗ e` in `B ⊗[A] B`
satisfies `g e ∈ 𝒪` and `ψ e = ε (g e)`. -/
theorem exists_lift_eq_of_tmul_one_eq_one_tmul (h : (algebraMap A B).IsVCover) {K : Type u}
    [Field K] (g : B →+* K) (𝒪 : ValuationSubring K) (hg : ∀ a, g (algebraMap A B a) ∈ 𝒪) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (ε : 𝒪 →+* W)
      (ψ : B →+* W), Function.Injective ε ∧ IsLocalHom ε ∧
        ∀ e : B, e ⊗ₜ[A] (1 : B) = 1 ⊗ₜ e → ∃ he : g e ∈ 𝒪, ψ e = ε ⟨g e, he⟩ := by
  obtain ⟨W, i₁, i₂, i₃, ε, ψ, hε, hloc, hψ⟩ :=
    (isVCover_iff _).mp h 𝒪 ((g.comp (algebraMap A B)).codRestrict 𝒪.toSubring hg)
  refine ⟨W, i₁, i₂, i₃, ε, ψ, hε, hloc, fun e he ↦ ?_⟩
  -- Extend `ε` to the fraction fields; there `ψ` and `ε ∘ g` agree on `A`, hence at `e`.
  let L := FractionRing W
  have hinj : Function.Injective ((algebraMap W L).comp ε) :=
    (IsFractionRing.injective W L).comp hε
  let j : K →+* L := IsFractionRing.lift hinj
  have hj (x : 𝒪) : j x = algebraMap W L (ε x) := IsFractionRing.lift_algebraMap hinj x
  have key : j (g e) = algebraMap W L (ψ e) :=
    Algebra.TensorProduct.apply_eq_apply_of_tmul_one_eq_one_tmul (g₁ := j.comp g)
      (g₂ := (algebraMap W L).comp ψ) (by
        ext a
        simpa using (hj ⟨g (algebraMap A B a), hg a⟩).trans
          (congrArg (algebraMap W L) congr($hψ a).symm)) he
  -- If `g e` were not in `𝒪`, its inverse would be a nonunit of `𝒪` that `ε` makes a unit.
  have hmem : g e ∈ 𝒪 := by
    by_contra hx
    have hne : g e ≠ 0 := fun h0 ↦ hx (h0 ▸ 𝒪.zero_mem)
    have hinv : (g e)⁻¹ ∈ 𝒪 := (𝒪.mem_or_inv_mem (g e)).resolve_left hx
    have hmul : ψ e * ε ⟨(g e)⁻¹, hinv⟩ = 1 := by
      apply IsFractionRing.injective W L
      rw [map_mul, ← key, ← hj, ← map_mul, mul_inv_cancel₀ hne, map_one, map_one]
    obtain ⟨u, hu⟩ : IsUnit (⟨(g e)⁻¹, hinv⟩ : 𝒪) :=
      (IsUnit.of_mul_eq_one (ψ e) ((mul_comm _ _).trans hmul)).of_map
    have h1 : (g e)⁻¹ * ((u⁻¹ : 𝒪ˣ) : 𝒪) = 1 := by
      simpa [hu] using congrArg Subtype.val u.mul_inv
    rw [inv_mul_eq_one₀ hne] at h1
    exact hx (h1 ▸ ((u⁻¹ : 𝒪ˣ) : 𝒪).property)
  exact ⟨hmem, IsFractionRing.injective W L (key.symm.trans (hj ⟨g e, hmem⟩))⟩

/-- Let `A →+* B` be a v-cover and `g : B →+* K` a homomorphism to a field. A valuation subring
of `K` containing the image of `A` contains `g e` for every `e` with `e ⊗ 1 = 1 ⊗ e` in
`B ⊗[A] B`. -/
theorem mem_valuationSubring_of_tmul_one_eq_one_tmul (h : (algebraMap A B).IsVCover) {K : Type u}
    [Field K] (g : B →+* K) (𝒪 : ValuationSubring K) (hg : ∀ a, g (algebraMap A B a) ∈ 𝒪)
    {e : B} (he : e ⊗ₜ[A] (1 : B) = 1 ⊗ₜ e) : g e ∈ 𝒪 := by
  obtain ⟨W, _, _, _, ε, ψ, -, -, H⟩ := h.exists_lift_eq_of_tmul_one_eq_one_tmul g 𝒪 hg
  exact (H e he).fst

/-- If `A →+* B` is a v-cover, every `e : B` with `e ⊗ 1 = 1 ⊗ e` in `B ⊗[A] B` is integral
over `A`. -/
theorem isIntegral_of_tmul_one_eq_one_tmul (h : (algebraMap A B).IsVCover) {e : B}
    (he : e ⊗ₜ[A] (1 : B) = 1 ⊗ₜ e) : _root_.IsIntegral A e :=
  .of_forall_mem_valuationSubring_residueField fun 𝔔 _ 𝒪 h𝒪 ↦
    h.mem_valuationSubring_of_tmul_one_eq_one_tmul (algebraMap B 𝔔.ResidueField) 𝒪
      (fun a ↦ by simpa [← IsScalarTower.algebraMap_apply] using h𝒪 a) he

/-- If `A →+* B` is a v-cover, the equalizer of the two coprojections `B ⇉ B ⊗[A] B`, and every
`A`-subalgebra of `B` contained in it, is integral over `A`. -/
theorem isIntegral_of_le_equalizer (h : (algebraMap A B).IsVCover) {E : Subalgebra A B}
    (hE : E ≤ AlgHom.equalizer (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)
      Algebra.TensorProduct.includeRight) :
    Algebra.IsIntegral A E :=
  E.isIntegral_iff.mpr fun _ he ↦ h.isIntegral_of_tmul_one_eq_one_tmul (hE he)

/-- If `A →+* B` is a v-cover, then `Spec E → Spec A` is surjective for every `A`-subalgebra `E`
of `B`. -/
theorem comap_algebraMap_subalgebra_surjective (h : (algebraMap A B).IsVCover)
    (E : Subalgebra A B) : Function.Surjective (PrimeSpectrum.comap (algebraMap A E)) :=
  (of_comp (f := algebraMap A E) (g := algebraMap E B) h).comap_surjective

/-- If `A →+* B` is a v-cover and `E` is an `A`-subalgebra of `B` contained in the equalizer of
the two coprojections `B ⇉ B ⊗[A] B`, then `Spec B → Spec E` is surjective. -/
theorem comap_algebraMap_surjective_of_le_equalizer (h : (algebraMap A B).IsVCover)
    {E : Subalgebra A B}
    (hE : E ≤ AlgHom.equalizer (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)
      Algebra.TensorProduct.includeRight) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap E B)) := by
  intro 𝔮
  -- A minimal prime `𝔮₀ ≤ 𝔮` is contracted from a prime `𝔔₀` of `B`.
  obtain ⟨𝔮₀, h𝔮₀, hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ 𝔮.asIdeal)
  obtain ⟨𝔔₀, _, h𝔔₀⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (f := algebraMap E B) Subtype.val_injective 𝔮₀ h𝔮₀
  let g : B →+* 𝔔₀.ResidueField := algebraMap B 𝔔₀.ResidueField
  -- The localization of `E` at `𝔮` maps to the residue field of `𝔔₀`; dominate its image.
  have hunit (s : 𝔮.asIdeal.primeCompl) : IsUnit ((g.comp (algebraMap E B)) s) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    refine s.property (hle ?_)
    rw [← h𝔔₀]
    exact (Ideal.algebraMap_residueField_eq_zero (I := 𝔔₀)).mp h0
  let f : Localization.AtPrime 𝔮.asIdeal →+* 𝔔₀.ResidueField := IsLocalization.lift hunit
  have hf (e : E) : f (algebraMap E (Localization.AtPrime 𝔮.asIdeal) e) = g e :=
    IsLocalization.lift_eq hunit e
  obtain ⟨𝒪, h𝒪, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  obtain ⟨W, _, _, _, ε, ψ, -, _, hψ⟩ := h.exists_lift_eq_of_tmul_one_eq_one_tmul g 𝒪 fun a ↦ by
    have := h𝒪 (algebraMap E (Localization.AtPrime 𝔮.asIdeal) (algebraMap A E a))
    rwa [hf] at this
  -- The lift `ψ` contracts the maximal ideal of `W` to a prime of `B` over `𝔮`.
  refine ⟨⟨(maximalIdeal W).comap ψ, inferInstance⟩, PrimeSpectrum.ext (Ideal.ext fun e ↦ ?_)⟩
  obtain ⟨he, heq⟩ := hψ e (hE e.property)
  have hcod : (⟨g e, he⟩ : 𝒪) = f.codRestrict 𝒪.toSubring h𝒪
      (algebraMap E (Localization.AtPrime 𝔮.asIdeal) e) := Subtype.ext (hf e).symm
  have hiff : IsUnit (ψ e) ↔ e ∈ 𝔮.asIdeal.primeCompl := by
    rw [heq, isUnit_map_iff ε, hcod, isUnit_map_iff (f.codRestrict 𝒪.toSubring h𝒪),
      IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔮.asIdeal]
  simpa [Ideal.primeCompl] using hiff.not_left

/-- If `A →+* B` is a v-cover and `E` is an `A`-subalgebra of `B` contained in the equalizer of
the two coprojections `B ⇉ B ⊗[A] B`, then a ring homomorphism from `E` to a field is determined
by its restriction to `A`. -/
theorem comp_algebraMap_injective_of_le_equalizer (h : (algebraMap A B).IsVCover)
    {E : Subalgebra A B}
    (hE : E ≤ AlgHom.equalizer (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)
      Algebra.TensorProduct.includeRight) (K : Type v) [Field K] :
    Function.Injective fun g : E →+* K ↦ g.comp (algebraMap A E) := by
  -- Every homomorphism `E →+* K` extends to `B` after enlarging the field.
  have key (g : E →+* K) : ∃ (Ω : Type max u v) (_ : Field Ω) (j : K →+* Ω) (k : B →+* Ω),
      k.comp (algebraMap E B) = j.comp g := by
    obtain ⟨𝔔, h𝔔⟩ := h.comap_algebraMap_surjective_of_le_equalizer hE
      ⟨RingHom.ker g, RingHom.ker_isPrime g⟩
    obtain ⟨Ω, i, j, k, hjk⟩ := RingHom.exists_field_comp_eq_comp_of_ker_eq g
      ((algebraMap B 𝔔.asIdeal.ResidueField).comp (algebraMap E B)) (by
        rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
        exact (congrArg PrimeSpectrum.asIdeal h𝔔).symm)
    exact ⟨Ω, i, j, k.comp (algebraMap B 𝔔.asIdeal.ResidueField), by
      rw [hjk, RingHom.comp_assoc]⟩
  intro g₁ g₂ hg
  obtain ⟨Ω₁, _, j₁, k₁, h₁⟩ := key g₁
  obtain ⟨Ω₂, _, j₂, k₂, h₂⟩ := key g₂
  obtain ⟨Ω, _, i₁, i₂, hi⟩ := RingHom.exists_field_comp_eq_comp_of_ker_eq j₁ j₂ (by
    rw [(RingHom.injective_iff_ker_eq_bot j₁).mp j₁.injective,
      (RingHom.injective_iff_ker_eq_bot j₂).mp j₂.injective])
  -- The two extensions agree on `A`, hence on `E`.
  ext e
  apply (i₁.comp j₁).injective
  have hA : (i₁.comp k₁).comp (algebraMap A B) = (i₂.comp k₂).comp (algebraMap A B) := by
    ext a
    simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply A E B]
    rw [show k₁ (algebraMap E B (algebraMap A E a)) = j₁ (g₁ (algebraMap A E a)) from
        congr($h₁ _),
      show k₂ (algebraMap E B (algebraMap A E a)) = j₂ (g₂ (algebraMap A E a)) from
        congr($h₂ _),
      show g₁ (algebraMap A E a) = g₂ (algebraMap A E a) from congr($hg a)]
    exact congr($hi _)
  have he := Algebra.TensorProduct.apply_eq_apply_of_tmul_one_eq_one_tmul hA (hE e.property)
  calc i₁ (j₁ (g₁ e)) = i₁ (k₁ (algebraMap E B e)) := congrArg i₁ congr($h₁ e).symm
    _ = i₂ (k₂ (algebraMap E B e)) := he
    _ = i₂ (j₂ (g₂ e)) := congrArg i₂ congr($h₂ e)
    _ = i₁ (j₁ (g₂ e)) := congr($hi (g₂ e)).symm

end RingHom.IsVCover
