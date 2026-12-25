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
  (2017), §7, especially 7.10–7.13, and §3 for products of valuation rings.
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
  [∀ i, Algebra (𝕎 R) (𝕎 (K i))]
theorem foo2 (a : 𝕎 R) : ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) a = 0 := sorry
variable {f : ∀ i, R →+* K i} 
theorem foo3 (a : 𝕎 R) : ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) a = 0 := sorry
theorem foo3' (a : 𝕎 R) (halg : ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) = WittVector.map (f i)): ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) a = 0 := sorry
theorem foo3'' (hR : (p : R) = 0) (hf : Injective (RingHom.pi f)) (a : 𝕎 R) (halg : ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) = WittVector.map (f i)): ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) a = 0 := sorry
variable [PerfectRing R p]
theorem foo4 (a : 𝕎 R) : ∀ i, algebraMap (𝕎 R) (𝕎 (K i)) a = 0 := sorry
