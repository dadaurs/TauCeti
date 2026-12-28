/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletedFamily
public import TauCeti.RingTheory.AdicCompletion.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Coordinates of a completed family

A family giving a basis after completion gives restricted coefficient
families. Finite steps can be read off from the support, and congruence
at any precision can be checked coefficient by coefficient.
-/

public noncomputable section

open Ideal AdicCompletion

namespace TauCeti.Prismatic.Nygaard

variable {S L ι : Type*} [CommRing S] [CommRing L] [Algebra S L] {g : ι → L}
  (p : ℕ) (hp : IsLeftRegular (p : L))
  (hi : ∀ (s : Finset ι) (c : ι → S), (p : L) ∣ ∑ i ∈ s, c i • g i →
    ∀ i ∈ s, (p : S) ∣ c i)
  (hs : ∀ x : L, ∃ y ∈ Submodule.span S (Set.range g), (p : L) ∣ x - y)

local notation "𝔭" => span (singleton (p : S))
local notation "F" => Finsupp.linearCombination S g

include hs in
theorem exists_linearCombination_mod_pow (n : ℕ) (x : L) :
    ∃ c : ι →₀ S, (p : L) ^ n ∣ x - F c := by
  have h := map_surjective_of_mkQ_comp_surjective (linearCombination_surjective_mod p hs)
  obtain ⟨z, hz⟩ := h (of (𝔭) L x)
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (z.val n)
  have he := congrArg (fun a ↦ a.val n) hz.symm
  rw [of_apply, map_val_apply, ← hc, Submodule.mkQ_apply, Submodule.mkQ_apply,
    LinearMap.reduceModIdeal_apply,
    Submodule.Quotient.eq, span_singleton_pow, Submodule.ideal_span_singleton_smul] at he
  obtain ⟨y, _, hy⟩ := he
  refine ⟨c, y, ?_⟩
  change (p : S) ^ n • y = _ at hy
  rwa [Algebra.smul_def, map_pow, map_natCast, eq_comm] at hy

variable [IsAdicComplete (span {(p : S)}) S] [IsAdicComplete (span {(p : S)}) L]

/-- Coordinates in the completed basis tend to zero `p`-adically. -/
def familyCoordinates : L ≃ₗ[S] (𝔭).restrictedFamilies ι :=
  (completedFamilyEquiv p hp hi hs).symm.trans
    (Module.Basis.adicCompletionCoordEquiv Finsupp.basisSingleOne (𝔭))

local notation "E" => familyCoordinates p hp hi hs

theorem familyCoordinates_linearCombination (c : ι →₀ S) (i : ι) :
    (E (F c) : ι → S) i = c i := by
  rw [← completedFamilyEquiv_of p hp hi hs, familyCoordinates, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Module.Basis.adicCompletionCoordEquiv_apply_coe,
    Module.Basis.adicCompletionCoord_of, Finsupp.basisSingleOne_repr]
  rfl

theorem familyCoordinates_basis [DecidableEq ι] (j i : ι) :
    (E (g j) : ι → S) i = if i = j then 1 else 0 := by
  simpa only [Finsupp.linearCombination_single, one_smul, Finsupp.single_apply] using
    familyCoordinates_linearCombination p hp hi hs (Finsupp.single j 1) i

theorem mem_span_image_iff_familyCoordinates {s : Set ι} (h : s.Finite) (x : L) :
    x ∈ Submodule.span S (g '' s) ↔ ∀ i ∉ s, (E x : ι → S) i = 0 := by
  rw [Finsupp.mem_span_image_iff_linearCombination]
  constructor
  · rintro ⟨c, hc, rfl⟩ i hi'
    rw [familyCoordinates_linearCombination]
    exact (Finsupp.mem_supported' _ _).mp hc i hi'
  · intro hx
    let c := Finsupp.ofSupportFinite (E x : ι → S)
      (h.subset (fun i hi' ↦ by_contra fun hn ↦ hi' (hx i hn)))
    refine ⟨c, (Finsupp.mem_supported' _ _).mpr hx, (E).injective ?_⟩
    refine Subtype.ext (funext fun i ↦ ?_)
    exact familyCoordinates_linearCombination p hp hi hs c i

theorem pow_dvd_familyCoordinates {n : ℕ} {x : L} (h : (p : L) ^ n ∣ x) (i : ι) :
    (p : S) ^ n ∣ (E x : ι → S) i := by
  obtain ⟨y, hy⟩ := h
  have he : x = (p : S) ^ n • y := by rw [Algebra.smul_def, map_pow, map_natCast, hy]
  rw [he, map_smul]
  exact ⟨(E y : ι → S) i, rfl⟩

theorem pow_dvd_iff_familyCoordinates (n : ℕ) (x : L) :
    (p : L) ^ n ∣ x ↔ ∀ i, (p : S) ^ n ∣ (E x : ι → S) i := by
  refine ⟨fun h ↦ pow_dvd_familyCoordinates p hp hi hs h, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_linearCombination_mod_pow p hs n x
  have hd (i : ι) : (p : S) ^ n ∣ c i := by
    have he := pow_dvd_familyCoordinates p hp hi hs hc i
    rw [map_sub, Submodule.coe_sub, Pi.sub_apply, familyCoordinates_linearCombination] at he
    exact (dvd_sub_right (h i)).mp he
  apply (dvd_sub_left _).mp hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.dvd_sum fun i _ ↦ ?_
  rw [Algebra.smul_def]
  have hcd := map_dvd (algebraMap S L) (hd i)
  rw [map_pow, map_natCast] at hcd
  exact hcd.mul_right _

variable {T M : Type*} [CommRing T] [CommRing M] [Algebra T M] {w : ι → M}
  (hp' : IsLeftRegular (p : M))
  (hi' : ∀ (s : Finset ι) (c : ι → T), (p : M) ∣ ∑ i ∈ s, c i • w i →
    ∀ i ∈ s, (p : T) ∣ c i)
  (hs' : ∀ x : M, ∃ y ∈ Submodule.span T (Set.range w), (p : M) ∣ x - y)
  [IsAdicComplete (span {(p : T)}) T] [IsAdicComplete (span {(p : T)}) M]

local notation "D" => familyCoordinates p hp' hi' hs'

/-- A comparison preserving coefficients and basis elements acts on
the whole completed module by applying the coefficient map entrywise. -/
theorem familyCoordinates_map (σ : S →+* T) (f : L →+* M)
    (hf : ∀ a, f (algebraMap S L a) = algebraMap T M (σ a))
    (hg : ∀ i, f (g i) = w i) (x : L) (i : ι) :
    (D (f x) : ι → T) i = σ ((E x : ι → S) i) := by
  classical
  have h (y : L) (hy : y ∈ Submodule.span S (Set.range g)) :
      (D (f y) : ι → T) i = σ ((E y : ι → S) i) := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [hg, familyCoordinates_basis, familyCoordinates_basis]
      split <;> simp
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, Submodule.coe_add, Pi.add_apply, ha, hb]
    | smul a y _ hy =>
      have hsmul : f (a • y) = σ a • f y := by
        rw [Algebra.smul_def, map_mul, hf, Algebra.smul_def]
      simp only [hsmul, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply,
        smul_eq_mul, map_mul, hy]
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : T)})).mpr
  intro n
  obtain ⟨c, hc⟩ := exists_linearCombination_mod_pow p hs n x
  have hy : F c ∈ Submodule.span S (Set.range g) := by
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ _
  have ha := map_dvd σ (pow_dvd_familyCoordinates p hp hi hs hc i)
  rw [map_pow, map_natCast, map_sub, Submodule.coe_sub, Pi.sub_apply, map_sub] at ha
  have hb := map_dvd f hc
  rw [map_pow, map_natCast, map_sub] at hb
  have hd := pow_dvd_familyCoordinates p hp' hi' hs' hb i
  rw [map_sub, Submodule.coe_sub, Pi.sub_apply, h _ hy] at hd
  rw [TauCeti.sModEq_span_singleton_pow_iff]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hd ha

end TauCeti.Prismatic.Nygaard
