/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.ArtinSchreier.Invariants
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Descent of maps between constant Witt Frobenius modules

A linear map after extension to the Witt vectors of an algebraically closed field descends
if and only if it commutes with Witt Frobenius on the first tensor factors.
The modules over the `p`-adic integers can contain torsion.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  [Algebra ℤ_[p] (WittVector p k)] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module ℤ_[p] M] [Module ℤ_[p] N]

/-- Base change commutes with the Frobenius acting on the Witt coefficients. -/
theorem baseChange_frobeniusLinearEquiv (g : M →ₗ[ℤ_[p]] N)
    (x : WittVector p k ⊗[ℤ_[p]] M) :
    g.baseChange (WittVector p k) ((frobeniusLinearEquiv p k).toLinearMap.rTensor M x) =
      (frobeniusLinearEquiv p k).toLinearMap.rTensor N (g.baseChange (WittVector p k) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Full faithfulness of scalar extension to constant Witt Frobenius modules. -/
theorem existsUnique_baseChange_iff_commutes_frobenius [IsAbsolutelyIntegrallyClosed k]
    (f : WittVector p k ⊗[ℤ_[p]] M →ₗ[WittVector p k] WittVector p k ⊗[ℤ_[p]] N) :
    (∃! g : M →ₗ[ℤ_[p]] N, g.baseChange (WittVector p k) = f) ↔
      ∀ x, f ((frobeniusLinearEquiv p k).toLinearMap.rTensor M x) =
        (frobeniusLinearEquiv p k).toLinearMap.rTensor N (f x) := by
  constructor
  · rintro ⟨g, rfl, -⟩
    exact baseChange_frobeniusLinearEquiv g
  intro hf
  let i := TensorProduct.mk ℤ_[p] (WittVector p k) M 1
  have h (m : M) : f (i m) ∈ LinearMap.ker ((frobeniusSubId p k).rTensor N) := by
    apply (exact_one_tmul_rTensor_frobeniusSubId N _).mpr
    apply ((existsUnique_one_tmul_eq_iff N _).mpr ?_).exists
    simpa [i] using (hf (i m)).symm
  let e := oneTmulFixedEquiv (p := p) (k := k) N
  let g := e.symm.toLinearMap.comp
    (((f.restrictScalars ℤ_[p]).comp i).codRestrict _ h)
  have hg (m : M) : (1 : WittVector p k) ⊗ₜ[ℤ_[p]] g m = f (i m) := by
    rw [← oneTmulFixedEquiv_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨_, h m⟩)
  refine ⟨g, ?_, ?_⟩
  · apply TensorProduct.AlgebraTensorModule.ext
    intro a m
    simpa [i, TensorProduct.smul_tmul'] using
      (congrArg (a • ·) (hg m)).trans (map_smul f a (i m)).symm
  · intro l hl
    have : Module.FaithfullyFlat ℤ_[p] (WittVector p k) := faithfullyFlat_padicConstants
    ext m
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℤ_[p]) (B := WittVector p k) N
    simpa [i] using (DFunLike.congr_fun hl (i m)).trans (hg m).symm

/-- An equivariant isomorphism descends to an isomorphism over the `p`-adic integers. -/
theorem existsUnique_baseChange_equiv_of_commutes_frobenius [IsAbsolutelyIntegrallyClosed k]
    (f : WittVector p k ⊗[ℤ_[p]] M ≃ₗ[WittVector p k] WittVector p k ⊗[ℤ_[p]] N)
    (hf : ∀ x, f ((frobeniusLinearEquiv p k).toLinearMap.rTensor M x) =
      (frobeniusLinearEquiv p k).toLinearMap.rTensor N (f x)) :
    ∃! g : M ≃ₗ[ℤ_[p]] N, g.baseChange ℤ_[p] (WittVector p k) M N = f := by
  have : Module.FaithfullyFlat ℤ_[p] (WittVector p k) := faithfullyFlat_padicConstants
  obtain ⟨g, hg, huniq⟩ :=
    (existsUnique_baseChange_iff_commutes_frobenius f.toLinearMap).mpr hf
  have hbij : Function.Bijective g := by
    rw [← LinearMap.baseChange_bijective_iff (A := WittVector p k) (f := g), hg]
    exact f.bijective
  refine ⟨LinearEquiv.ofBijective g hbij, ?_, ?_⟩
  · exact LinearEquiv.toLinearMap_injective hg
  · intro e he
    exact LinearEquiv.toLinearMap_injective
      (huniq e.toLinearMap (congrArg LinearEquiv.toLinearMap he))

end TauCeti.WittVector
