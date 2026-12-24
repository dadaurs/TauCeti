/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
public import TauCeti.RingTheory.Filtration.Demazure.BaseChange
public import TauCeti.RingTheory.WittVector.Tensor.Product
import TauCeti.Algebra.Module.PseudoCoherent.IsogenyCokernel.Detection
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.Filtration.BaseChange.Detection
import TauCeti.RingTheory.Filtration.Demazure.ValuationRing
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.Pi
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.Units

/-!
# Demazure filtrations over the Witt vectors of a product of valuation rings

Let `V i` be a family of perfect valuation rings of characteristic `p`, possibly infinite, with
fields of fractions `K i`, and let `R` be the product of the `V i`. Let `Q` be the cokernel of an
isogeny of finite projective `W(R)`-modules, that is, a `1`-fpd module in which every element is
killed by a power of `p`. This file shows that a family of Demazure filtrations of the same type
`μ` for the ideal `(p)` on the modules `W(K i) ⊗ Q` extends uniquely to a Demazure filtration of
type `μ` on `Q`. Every perfect ring of characteristic `p` has a v-cover by such a product `R`, so
this is how Demazure filtrations are constructed locally for the v-topology.

The steps of any Demazure filtration over `W(R)` are determined by their base changes to the
`W(K i)`. For this `R` can be any perfect ring of characteristic `p`, and the `K i` any reduced
rings under `R` such that `R → ∏ i, K i` is injective. The type of the filtration does not enter, so
this compares steps of filtrations of different types.

## Main results

* `TauCeti.WittVector.mem_span_p_of_forall_mem_map`: divisibility by `p` in `W(R)` is detected by
  the `W(K i)`.
* `TauCeti.WittVector.mem_demazureFiltration_N_iff_of_injective`: so are the steps of a Demazure
  filtration.
* `TauCeti.WittVector.mem_demazureFiltration_N_iff_forall_fractionRing`: the same for the
  fraction fields of the factors of a product.
* `TauCeti.WittVector.existsUnique_demazureFiltration_pi_valuationRing`: Demazure filtrations over
  the `W(K i)` extend uniquely to `W(∏ i, V i)`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13, and Lemma 6.2 for v-covers by products of valuation rings.
-/

public section

open Function TensorProduct _root_.WittVector TauCeti.Module

universe w

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

variable {ι : Type*}

section Detection

variable {R : Type*} [CommRing R] {K : ι → Type*} [∀ i, CommRing (K i)]
  [∀ i, Algebra (WittVector p R) (WittVector p (K i))] {f : ∀ i, R →+* K i} [PerfectRing R p]

/-- **Divisibility by `p` is detected by a jointly injective family.** Let `R` be a perfect ring
with `p = 0`, and let `f i : R → K i` be a jointly injective family of ring homomorphisms. If the
image of `a : W(R)` in `W(K i)` is divisible by `p` for all `i`, then `a` is divisible by `p`. -/
theorem mem_span_p_of_forall_mem_map (hR : (p : R) = 0) (hf : Injective (RingHom.pi f))
    (halg : ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) = WittVector.map (f i)) {a : 𝕎 R}
    (ha : ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) a ∈
      (Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R) (𝕎 (K i)))) :
    a ∈ Ideal.span {(p : 𝕎 R)} := by
  rw [← ker_constantCoeff_of_natCast_eq_zero hR, RingHom.mem_ker, constantCoeff_apply]
  refine (injective_iff_map_eq_zero _).1 hf _ (funext fun i ↦ ?_)
  -- The zeroth coordinate of a multiple of `p` in `W(K i)` is zero, since `p = 0` in `K i`.
  have hK : (p : K i) = 0 := by rw [← map_natCast (f i), hR, map_zero]
  obtain ⟨b, hb⟩ : (p : 𝕎 (K i)) ∣ algebraMap (𝕎 R) (𝕎 (K i)) a := by
    simpa [Ideal.map_span, Ideal.mem_span_singleton] using ha i
  have h := congrArg constantCoeff hb
  rw [map_mul, map_natCast, hK, zero_mul, halg, constantCoeff_apply, map_coeff] at h
  exact h

variable [∀ i, IsReduced (K i)] {Q : Type*} [AddCommGroup Q] [Module (WittVector p R) Q] {κ : Type*}
  [Fintype κ] {μ : κ → ℕ}

/-- **The steps of a Demazure filtration are detected by a jointly injective family.** Let `R` be a
perfect ring with `p = 0`, and let `f i : R → K i` be a jointly injective family of homomorphisms to
reduced rings. An element `x` lies in the `j`-th step of a Demazure filtration over `W(R)` if and
only if `1 ⊗ x` lies in its base change to `W(K i)` for all `i`. -/
theorem mem_demazureFiltration_N_iff_of_injective (hR : (p : R) = 0) (hf : Injective (RingHom.pi f))
    (halg : ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) = WittVector.map (f i))
    (G : (Ideal.span {(p : 𝕎 R)}).DemazureFiltration μ Q) (j : ℕ) (x : Q) :
    x ∈ G.N j ↔ ∀ i, (1 : 𝕎 (K i)) ⊗ₜ[𝕎 R] x ∈ (G.N j).baseChange (𝕎 (K i)) :=
  G.toFiltration.mem_N_iff_forall_one_tmul_mem_baseChange
    (fun _ ↦ lTensor_subtype_span_p_injective_of_isReduced)
    (fun _ ↦ mem_span_p_of_forall_mem_map hR hf halg) G.N_zero j
    (fun _ _ ↦ inferInstance) x

end Detection

section Pi

variable {V : ι → Type*} [∀ i, CommRing (V i)] [∀ i, CharP (V i) p] [∀ i, PerfectRing (V i) p]
  {κ : Type*} [Fintype κ] {μ : κ → ℕ}

omit [Fact p.Prime] [∀ i, PerfectRing (V i) p] in
variable (p V) in
/-- In a product of rings of characteristic `p`, possibly empty, `p = 0`. -/
private theorem natCast_pi_eq_zero : (p : ∀ i, V i) = 0 :=
  funext fun i ↦ CharP.cast_eq_zero (V i) p

omit [∀ i, CharP (V i) p] [∀ i, PerfectRing (V i) p] in
/-- A product of rings embeds into the product of their total rings of fractions. -/
private theorem injective_pi_algebraMap_comp_eval (K : ι → Type*) [∀ i, CommRing (K i)]
    [∀ i, Algebra (V i) (K i)] [∀ i, IsFractionRing (V i) (K i)] :
    Injective (RingHom.pi fun i ↦ (algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)) :=
  fun _ _ h ↦ funext fun i ↦ IsFractionRing.injective (V i) (K i) (congrFun h i)

/-- **The steps of a Demazure filtration over a product are detected by the fraction fields.** Let
`V i` be perfect rings of characteristic `p` with total rings of fractions `K i`. Then an element
`x` lies in the `j`-th step of a Demazure filtration over `W(∏ i, V i)` if and only if `1 ⊗ x` lies
in its base change to `W(K i)` for all `i`. In particular a step of one filtration and a step of
another one, of any types, are equal if their base changes to all `W(K i)` are. -/
theorem mem_demazureFiltration_N_iff_forall_fractionRing (K : ι → Type*) [∀ i, CommRing (K i)]
    [∀ i, Algebra (V i) (K i)] [∀ i, IsFractionRing (V i) (K i)]
    [∀ i, Algebra (𝕎 (∀ i, V i)) (𝕎 (K i))]
    (halg : ∀ i, algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)) =
      WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)))
    {Q : Type*} [AddCommGroup Q] [Module (𝕎 (∀ i, V i)) Q]
    (G : (Ideal.span {(p : 𝕎 (∀ i, V i))}).DemazureFiltration μ Q) (j : ℕ) (x : Q) :
    x ∈ G.N j ↔ ∀ i, (1 : 𝕎 (K i)) ⊗ₜ[𝕎 (∀ i, V i)] x ∈ (G.N j).baseChange (𝕎 (K i)) := by
  have (i : ι) : IsReduced (K i) :=
    have := isReduced_of_perfectRing (V i) p
    IsLocalization.isReduced (nonZeroDivisors (V i)) (K i)
  exact mem_demazureFiltration_N_iff_of_injective (natCast_pi_eq_zero p V)
    (injective_pi_algebraMap_comp_eval K) halg G j x

/-- **Demazure filtrations extend over products of valuation rings.** Let `V i` be perfect valuation
rings of characteristic `p` with fields of fractions `K i`, and let `Q` be a `1`-fpd module over
`W(∏ i, V i)` whose elements are killed by powers of `p`, that is, the cokernel of an isogeny. Then
every family of Demazure filtrations of type `μ` on the `W(K i) ⊗ Q` comes from a unique Demazure
filtration of type `μ` on `Q`. -/
theorem existsUnique_demazureFiltration_pi_valuationRing {V K : ι → Type w} [∀ i, CommRing (V i)]
    [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, CharP (V i) p]
    [∀ i, PerfectRing (V i) p] [∀ i, Field (K i)] [∀ i, Algebra (V i) (K i)]
    [∀ i, IsFractionRing (V i) (K i)] [∀ i, Algebra (𝕎 (∀ i, V i)) (𝕎 (K i))]
    (halg : ∀ i, algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)) =
      WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)))
    {Q : Type*} [AddCommGroup Q] [Module (𝕎 (∀ i, V i)) Q]
    (hQ : Module.IsFPD (𝕎 (∀ i, V i)) Q 1)
    (htors : Module.IsTorsion' Q (Submonoid.powers (p : 𝕎 (∀ i, V i))))
    (F : ∀ i, ((Ideal.span {(p : 𝕎 (∀ i, V i))}).map
      (algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)))).DemazureFiltration μ (𝕎 (K i) ⊗[𝕎 (∀ i, V i)] Q)) :
    ∃! G : (Ideal.span {(p : 𝕎 (∀ i, V i))}).DemazureFiltration μ Q,
      ∀ i, G.baseChange (𝕎 (K i)) lTensor_subtype_span_p_injective_of_isReduced = F i := by
  have hV := natCast_pi_eq_zero p V
  have hK (i : ι) : (p : K i) = 0 := by
    rw [← map_natCast (algebraMap (V i) (K i)), CharP.cast_eq_zero, map_zero]
  have (i : ι) : PerfectRing (K i) p := IsFractionRing.perfectRing (V i) p
  have := hQ.isPseudoCoherentOver.finite
  -- `W(K i) ⧸ p` is `K i`, by the zeroth coordinate.
  let e (i : ι) : 𝕎 (K i) ⧸ (Ideal.span {(p : 𝕎 (∀ i, V i))}).map
      (algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i))) ≃+* K i :=
    (Ideal.quotEquivOfEq (by simp [Ideal.map_span])).trans (quotientPEquivOfNatCastEqZero (hK i))
  refine Ideal.DemazureFiltration.existsUnique_forall_baseChange_eq (K := K)
    (Submodule.fg_span_singleton _) (quotientPEquivOfNatCastEqZero hV) e (fun i a ↦ ?_) _
    (fun x hx ↦ ?_) F
  · rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, quotientPEquivOfNatCastEqZero_mk,
      quotientPEquivOfNatCastEqZero_mk, halg, map_coeff, RingHom.comp_apply, Pi.evalRingHom_apply]
  · refine hQ.eq_zero_of_forall_one_tmul_eq_zero htors (fun i ↦ ?_) (fun a ha ↦ ?_) hx
    · rw [map_natCast]
      exact p_mem_nonZeroDivisors_of_isReduced
    · refine Ideal.mem_span_singleton.1
        (mem_span_p_of_forall_mem_map hV (injective_pi_algebraMap_comp_eval K) halg fun i ↦ ?_)
      simpa [Ideal.map_span, Ideal.mem_span_singleton] using ha i

end Pi

end TauCeti.WittVector
