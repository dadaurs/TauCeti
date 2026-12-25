/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Prime

import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Flat.Ideal

/-!
# Prime ideals detect elements of flat modules over reduced rings

An element of a reduced ring that lies in every prime ideal is zero. The same holds for an element
`x` of a flat module `P` over a reduced ring `A`: if `x ∈ 𝔭 P` for every prime ideal `𝔭` of `A`,
then `x = 0`. No finiteness of `P` is assumed. Flatness is used through the identity
`(I ∩ J) P = I P ∩ J P` for ideals `I`, `J`.

For a homomorphism `A → K` with kernel `𝔭`, the condition `x ∈ 𝔭 P` says that `x` vanishes in
`K ⊗[A] P`. So an element of `P` is determined by its images over the residue fields of `A`, or
over any other family of rings under `A` in which every prime ideal occurs as a kernel, for instance
perfect fields.

## Main results

* `Module.Flat.one_tmul_eq_zero_iff_mem_ker_smul_top`: the kernel of `P → B ⊗[A] P` is
  `ker (A → B) P`.
* `Module.Flat.exists_isPrime_notMem_smul_top`: a nonzero element of `P` lies outside `𝔭 P` for
  some prime ideal `𝔭`.
-/

public section

open TensorProduct

namespace Module.Flat

variable {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P] [Module.Flat A P]

/-- For a flat module `P` over `A`, the kernel of `P → B ⊗[A] P` is `I P`, where `I` is the kernel
of `A → B`. -/
theorem one_tmul_eq_zero_iff_mem_ker_smul_top {B : Type*} [CommRing B] [Algebra A B] {x : P} :
    (1 : B) ⊗ₜ[A] x = 0 ↔ x ∈ RingHom.ker (algebraMap A B) • (⊤ : Submodule A P) := by
  let j : (A ⧸ RingHom.ker (algebraMap A B)) →ₐ[A] B := Ideal.kerLiftAlg (Algebra.ofId A B)
  have hj : Function.Injective (j.toLinearMap.rTensor P) :=
    rTensor_preserves_injective_linearMap _ (Ideal.kerLiftAlg_injective (Algebra.ofId A B))
  rw [← Submodule.Quotient.mk_eq_zero, ← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
    LinearEquiv.map_eq_zero_iff, ← map_eq_zero_iff _ hj]
  simp

/-- **Prime ideals detect elements of flat modules over reduced rings.** A nonzero element `x` of
a flat module `P` over a reduced ring does not lie in `𝔭 P` for some prime ideal `𝔭`. -/
theorem exists_isPrime_notMem_smul_top [IsReduced A] {x : P} (hx : x ≠ 0) :
    ∃ 𝔭 : Ideal A, 𝔭.IsPrime ∧ x ∉ 𝔭 • (⊤ : Submodule A P) := by
  let S : Set (Ideal A) := {I | I.IsRadical ∧ x ∉ I • (⊤ : Submodule A P)}
  -- The set `S` has a maximal element, which will be a prime ideal.
  have hchain (c : Set (Ideal A)) (hc : c ⊆ S) (hc' : IsChain (· ≤ ·) c) (J : Ideal A)
      (hJ : J ∈ c) : ∃ I ∈ S, ∀ z ∈ c, z ≤ I := by
    refine ⟨sSup c, ⟨fun r ⟨n, hn⟩ ↦ ?_, ?_⟩, fun _ ↦ le_sSup⟩
    · rw [Submodule.mem_sSup_of_directed ⟨J, hJ⟩ hc'.directedOn] at hn ⊢
      obtain ⟨I, hI, hn⟩ := hn
      exact ⟨I, hI, (hc hI).1 ⟨n, hn⟩⟩
    · have : Nonempty c := ⟨J, hJ⟩
      have hdir : Directed (· ≤ ·) fun I : c ↦ I.val • (⊤ : Submodule A P) :=
        (directedOn_iff_directed.mp hc'.directedOn).mono_comp _ fun _ _ h ↦
          Submodule.smul_mono_left h
      rw [sSup_eq_iSup', Submodule.iSup_smul, Submodule.mem_iSup_of_directed _ hdir]
      exact fun ⟨I, hI⟩ ↦ (hc I.property).2 hI
  obtain ⟨I, -, ⟨hrad, hxI⟩, hmax⟩ := zorn_le_nonempty₀ S hchain ⊥
    ⟨Ideal.isRadical_bot, by simpa using hx⟩
  refine ⟨I, Ideal.isPrime_iff.mpr ⟨fun h ↦ hxI (by simp [h]), fun {a b} hab ↦ ?_⟩, hxI⟩
  by_contra! h
  -- If `a, b ∉ I`, then `x` lies in `J P` for the radicals `J` of `I + (a)` and `I + (b)`, whose
  -- intersection is `I`.
  have hmem {a : A} (ha : a ∉ I) : x ∈ (I ⊔ Ideal.span {a}).radical • (⊤ : Submodule A P) := by
    by_contra hx'
    exact ha (hmax ⟨Ideal.radical_isRadical _, hx'⟩ (le_sup_left.trans Ideal.le_radical)
      (Ideal.le_radical (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))))
  have hle : (I ⊔ Ideal.span {a}) * (I ⊔ Ideal.span {b}) ≤ I := by
    simp [Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
      Ideal.mul_le_left, Ideal.mul_le_right, hab]
  refine hxI (Submodule.smul_mono_left (hrad.radical_le_iff.mpr hle) ?_)
  rw [Ideal.radical_mul, inf_smul_top]
  exact ⟨hmem h.1, hmem h.2⟩

end Module.Flat
