/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.InvertedSystem
public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Comparison with a Frobenius-fixed basis after inverting μ

Suppose a basis of a Witt module and its Frobenius image are related in both
directions over the localization at the shifted cyclotomic period. Then the basis
and any Frobenius-fixed basis generate the same submodule over the localization at μ.
Both inclusions are computed inside the original Witt module.
-/

public section

noncomputable section

open Module

namespace TauCeti.Perfectoid

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {p : ℕ} [Fact p.Prime] {S k Γ ι κ M : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [PerfectRing k p] [LinearOrderedCommGroupWithZero Γ] [Finite ι]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)
  [AddCommGroup M] [Module (WittVector p k) M]
  (F : M ≃ₛₗ[(WittVector.frobeniusEquiv p k : WittVector p k →+* WittVector p k)] M)
  (b : Basis ι (WittVector p k) M)
  (ha : ∀ i j, b.repr (F (b i)) j ∈ Set.range (xiTildeWittMap p f hε))
  (hb : ∀ i j, (b.mapₛₗ F).repr (b i) j ∈ Set.range (xiTildeWittMap p f hε))

private theorem coord_expand {ι : Type*} [Fintype ι] {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (e : Basis ι R N) (u : Basis κ R N) (x : N) (j : κ) :
    u.repr x j = ∑ i, e.repr x i * u.repr (e i) j := by
  conv_lhs => rw [← e.sum_repr x]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

include hf hv hb in
/-- The coordinates of any fixed vector have at most powers of μ as denominators. -/
theorem repr_fixed_mem_range_muWittMap (x : M) (hx : F x = x) (i : ι) :
    b.repr x i ∈ Set.range (muWittMap p f hε) := by
  let := Fintype.ofFinite ι
  choose B hB using hb
  refine mem_range_muWittMap_of_frobenius_eq f hf v hv hε (fun i j ↦ B j i)
    (fun j ↦ b.repr x j) (fun j ↦ ?_) i
  have he : WittVector.frobenius (b.repr x j) = (b.mapₛₗ F).repr x j := by
    rw [Basis.mapₛₗ_repr, F.symm_apply_eq.mpr hx.symm]
    rfl
  rw [he, coord_expand b (b.mapₛₗ F)]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hB, mul_comm]

variable (t : Basis κ (WittVector p k) M) (ht : ∀ j, F (t j) = t j)

include hf hv ha ht in
/-- Conversely the original basis vectors have μ-localized coordinates in a fixed basis. -/
theorem fixed_repr_mem_range_muWittMap (i : ι) (j : κ) :
    t.repr (b i) j ∈ Set.range (muWittMap p f hε) := by
  let := Fintype.ofFinite ι
  choose A hA using ha
  refine mem_range_muWittMap_of_frobenius_eq f hf v hv hε A
    (fun l ↦ t.repr (b l) j) (fun l ↦ ?_) i
  have he : WittVector.frobenius (t.repr (b l) j) = (t.mapₛₗ F).repr (F (b l)) j := by
    rw [Basis.mapₛₗ_repr, F.symm_apply_apply]
    rfl
  have ht' : t.mapₛₗ F = t := by ext a; rw [Basis.mapₛₗ_apply, ht]
  rw [he, ht', coord_expand b t]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hA]

private theorem mem_span_of_repr_mem_range {D R N : Type*} [CommRing D] [CommRing R]
    [AddCommGroup N] [Module R N] (r : D →+* R) (e : Basis ι R N) (x : N)
    (h : ∀ i, e.repr x i ∈ Set.range r) :
    letI := Module.compHom N r
    x ∈ Submodule.span D (Set.range e) := by
  let := Module.compHom N r
  let := Fintype.ofFinite ι
  rw [← e.sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨a, ha⟩ := h i
  rw [← ha]
  exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self i))

variable [Finite κ]

include hf hv ha hb ht in
/-- Equality of the original and fixed lattices inside the common Witt extension
after inverting the cyclotomic parameter. -/
theorem span_muWittMap_eq_span_fixed_basis :
    letI := Module.compHom M (muWittMap p f hε)
    Submodule.span (Localization.Away (mu p ε)) (Set.range b) =
      Submodule.span (Localization.Away (mu p ε)) (Set.range t) := by
  let := Module.compHom M (muWittMap p f hε)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact mem_span_of_repr_mem_range _ t _ (fixed_repr_mem_range_muWittMap f hf v hv hε F b ha t ht i)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact mem_span_of_repr_mem_range _ b _
      (repr_fixed_mem_range_muWittMap f hf v hv hε F b hb _ (ht j))

end TauCeti.Perfectoid
