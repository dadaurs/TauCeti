/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.ArtinSchreier.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Integral Witt Frobenius invariants after extension of scalars

For a perfect algebraically closed field of characteristic `p`, extending any
`ℤ_[p]`-module to the Witt vectors and then taking fixed vectors recovers the module.
Surjectivity in the scalar Artin–Schreier–Witt sequence lets us use right exactness
even for torsion coefficients. Faithful flatness then gives uniqueness.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
variable [Algebra ℤ_[p] (WittVector p k)]

/-- The extension of the `p`-adic integers to the Witt vectors of a perfect field
is faithfully flat. -/
theorem faithfullyFlat_padicConstants : Module.FaithfullyFlat ℤ_[p] (WittVector p k) := by
  have : Module.IsTorsionFree ℤ_[p] (WittVector p k) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, algebraMap_eq_padicConstants]
    exact padicConstants_injective
  have : IsLocalHom (algebraMap ℤ_[p] (WittVector p k)) := by
    constructor
    intro a ha
    by_contra h
    obtain ⟨b, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd a).mp (PadicInt.not_isUnit_iff.mp h)
    have hu := ha.map (constantCoeff (p := p))
    rw [map_mul, map_natCast, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at hu
    exact not_isUnit_zero hu
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

variable [IsAbsolutelyIntegrallyClosed k] (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]

/-- Surjectivity of the linear Artin–Schreier–Witt operator. -/
theorem surjective_frobeniusSubId : Function.Surjective (frobeniusSubId p k) := by
  intro a
  obtain ⟨b, hb⟩ := surjective_frobenius_sub_mul 1 a
  exact ⟨b, by simpa only [frobeniusSubId_apply, one_mul] using hb⟩

/-- The Artin–Schreier–Witt operator remains surjective with arbitrary module coefficients. -/
theorem surjective_rTensor_frobeniusSubId :
    Function.Surjective ((frobeniusSubId p k).rTensor M) := by
  exact LinearMap.rTensor_surjective M surjective_frobeniusSubId

/-- The Artin–Schreier–Witt sequence is exact after tensoring with any module,
including modules killed by a power of `p`. -/
theorem exact_one_tmul_rTensor_frobeniusSubId :
    Function.Exact (TensorProduct.mk ℤ_[p] (WittVector p k) M 1)
      ((frobeniusSubId p k).rTensor M) := by
  have he : Function.Exact (Algebra.linearMap ℤ_[p] (WittVector p k)) (frobeniusSubId p k) := by
    intro w
    rw [frobeniusSubId_apply, sub_eq_zero, frobenius_eq_self_iff]
    simp only [Set.mem_range, Algebra.linearMap_apply, algebraMap_eq_padicConstants]
  intro z
  rw [rTensor_exact M he surjective_frobeniusSubId z]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨m, rfl⟩ := (TensorProduct.lid ℤ_[p] M).symm.surjective t
    exact ⟨m, by simp⟩
  · rintro ⟨m, rfl⟩
    exact ⟨1 ⊗ₜ[ℤ_[p]] m, by simp⟩

/-- Scalar extension followed by taking Frobenius invariants recovers the original
module via the canonical map sending `m` to `1 ⊗ m`. -/
def oneTmulFixedEquiv :
    M ≃ₗ[ℤ_[p]] LinearMap.ker ((frobeniusSubId p k).rTensor M) := by
  have : Module.FaithfullyFlat ℤ_[p] (WittVector p k) := faithfullyFlat_padicConstants
  let i := TensorProduct.mk ℤ_[p] (WittVector p k) M 1
  have he := exact_one_tmul_rTensor_frobeniusSubId (p := p) (k := k) M
  refine LinearEquiv.ofBijective (i.codRestrict _ fun m ↦ (he _).mpr ⟨m, rfl⟩) ⟨?_, ?_⟩
  · exact fun _ _ h ↦ Module.FaithfullyFlat.tensorProduct_mk_injective
      (A := ℤ_[p]) (B := WittVector p k) M (congrArg Subtype.val h)
  · intro z
    obtain ⟨m, hm⟩ := (he z.val).mp z.property
    exact ⟨m, Subtype.ext hm⟩

@[simp]
theorem oneTmulFixedEquiv_apply (m : M) :
    (oneTmulFixedEquiv (p := p) (k := k) M m).val = (1 : WittVector p k) ⊗ₜ[ℤ_[p]] m :=
  by rfl

/-- A vector fixed by `φ ⊗ id` descends uniquely. -/
theorem existsUnique_one_tmul_eq_iff (z : WittVector p k ⊗[ℤ_[p]] M) :
    (∃! m : M, (1 : WittVector p k) ⊗ₜ[ℤ_[p]] m = z) ↔
      (frobeniusLinearEquiv p k).toLinearMap.rTensor M z = z := by
  have h : frobeniusSubId p k = (frobeniusLinearEquiv p k).toLinearMap - LinearMap.id := by
    ext w
    simp
  have he := exact_one_tmul_rTensor_frobeniusSubId (p := p) (k := k) M z
  rw [h, LinearMap.rTensor_sub, LinearMap.rTensor_id, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero] at he
  rw [he]
  have : Module.FaithfullyFlat ℤ_[p] (WittVector p k) := faithfullyFlat_padicConstants
  exact ⟨ExistsUnique.exists, fun ⟨m, hm⟩ ↦ ⟨m, hm, fun _ hy ↦
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℤ_[p]) (B := WittVector p k) M
      (hy.trans hm.symm)⟩⟩

end TauCeti.WittVector
