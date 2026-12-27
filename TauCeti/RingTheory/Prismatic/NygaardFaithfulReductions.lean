/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardPrismDetection
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Faithful reductions from flat reductions

For the descent argument of Bhatt–Scholze, Proposition 12.8 (4), the
faithfulness of the ordinary reductions only needs to be checked on
the special fibre. Flatness at each power and equality of the extended
ideals then suffice.
-/

public noncomputable section

open Ideal TensorProduct

namespace TauCeti.Prismatic.Nygaard.FaithfulReduction

universe u

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {f : A →+* B}

private theorem eq_top_of_map_mk_eq_top {K L : Ideal A} (h : K ≤ L)
    (he : L.map (Ideal.Quotient.mk K) = ⊤) : L = ⊤ := by
  have hh := congrArg (Ideal.comap (Ideal.Quotient.mk K)) he
  rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, sup_eq_left.mpr h, Ideal.comap_top] at hh

/-- Special fibre faithfulness detects proper ideals containing the
ideal of definition. -/
theorem proper_map (red : FaithfulReduction f I (I.map f)) {L : Ideal A} (hl : I ≤ L)
    (hne : L ≠ ⊤) : L.map f ≠ ⊤ := by
  let _ := red.alg
  have := red.flat
  intro h
  have he := (L.map (Ideal.Quotient.mk I)).comap_map_eq_self_of_faithfullyFlat
    (B := B ⧸ I.map f)
  rw [Ideal.map_map, red.comm, ← Ideal.map_map, h, Ideal.map_top, Ideal.comap_top] at he
  exact hne (eq_top_of_map_mk_eq_top hl he.symm)

/-- Flatness at a finite thickening and faithful flatness at level one
give faithful flatness at that thickening. -/
theorem faithfullyFlat_power (red : FaithfulReduction f I (I.map f)) (m : ℕ)
    [Algebra (A ⧸ I ^ m) (B ⧸ (I ^ m).map f)]
    [Module.Flat (A ⧸ I ^ m) (B ⧸ (I ^ m).map f)]
    (hsq : (algebraMap (A ⧸ I ^ m) (B ⧸ (I ^ m).map f)).comp (Ideal.Quotient.mk (I ^ m)) =
      (Ideal.Quotient.mk ((I ^ m).map f)).comp f) :
    Module.FaithfullyFlat (A ⧸ I ^ m) (B ⧸ (I ^ m).map f) := by
  refine ⟨fun L hL ↦ ?_⟩
  rw [Ideal.smul_top_eq_map]
  apply (Submodule.restrictScalars_eq_top_iff _ _ _).ne.mpr
  let K := L.comap (Ideal.Quotient.mk (I ^ m))
  have hk : I ^ m ≤ K := by
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact L.zero_mem
  have hp : K.IsPrime := hL.isPrime.comap _
  have hi : I ≤ K := fun x hx ↦ hp.mem_of_pow_mem m (hk (Ideal.pow_mem_pow hx m))
  have he : K.map (Ideal.Quotient.mk (I ^ m)) = L :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  intro h
  rw [← he, Ideal.map_map, hsq, ← Ideal.map_map] at h
  exact red.proper_map hi hp.ne_top (eq_top_of_map_mk_eq_top (Ideal.map_mono hk) h)

variable [Algebra A B]

/-- The special fibre as a tensor product supplies the reduction square. -/
def of_tensor (I : Ideal A) [Module.FaithfullyFlat (A ⧸ I) ((A ⧸ I) ⊗[A] B)] :
    FaithfulReduction (algebraMap A B) I (I.map (algebraMap A B)) where
  alg := inferInstance
  flat := Module.FaithfullyFlat.of_linearEquiv (R := A ⧸ I) (M := (A ⧸ I) ⊗[A] B)
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv
  comm := rfl

/-- The family of faithful reductions used for detection. -/
def powers (I : Ideal A) [Module.FaithfullyFlat (A ⧸ I) ((A ⧸ I) ⊗[A] B)]
    (hflat : ∀ m : ℕ, Module.Flat (A ⧸ I ^ m) ((A ⧸ I ^ m) ⊗[A] B)) (m : ℕ) :
    FaithfulReduction (algebraMap A B) (I ^ m) (I.map (algebraMap A B) ^ m) := by
  rw [← Ideal.map_pow]
  have := hflat m
  have := Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (I ^ m)).toLinearEquiv
  exact ⟨inferInstance, faithfullyFlat_power (of_tensor I) m rfl, rfl⟩

end TauCeti.Prismatic.Nygaard.FaithfulReduction
