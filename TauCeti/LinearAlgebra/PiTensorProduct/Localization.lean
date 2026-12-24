/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Localization of indexed tensor products

Let `S` be a submonoid of a commutative semiring `R` and let `f i : M i → N i` be a finite nonempty
family of `R`-linear maps which are localizations at `S`. Then the induced map
`⨂[R] i, M i → ⨂[R] i, N i` of tensor products is a localization at `S`. For two factors this is an
instance in Mathlib. For the empty family it fails unless `S` consists of units, since the map is
then the identity of `R`.

## Main results

* `PiTensorProduct.isLocalizedModule_map`: the tensor product of localizations is a localization.
-/

public section

open TensorProduct

namespace PiTensorProduct

universe u v w x

variable {R : Type u} [CommSemiring R] (S : Submonoid R)

/-- The tensor product of the localizations of a nonempty family indexed by `Fin (n + 1)`. -/
private theorem isLocalizedModule_map_fin (n : ℕ) {M : Fin (n + 1) → Type v}
    {N : Fin (n + 1) → Type w} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] (f : ∀ i, M i →ₗ[R] N i)
    [∀ i, IsLocalizedModule S (f i)] : IsLocalizedModule S (map f) := by
  induction n with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have h : map f = (subsingletonEquiv (R := R) (s := N) 0).symm.toLinearMap ∘ₗ f 0 ∘ₗ
        (subsingletonEquiv (R := R) (s := M) 0).toLinearMap := by
      ext
      simp [LinearEquiv.eq_symm_apply, subsingletonEquiv_apply_tprod]
    rw [h]
    infer_instance
  | succ n ih =>
    have h : map f = (finConsEquiv R N).toLinearMap ∘ₗ
        TensorProduct.map (f 0) (map fun i ↦ f i.succ) ∘ₗ (finConsEquiv R M).symm.toLinearMap := by
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := (finConsEquiv R M).surjective x
      simp
    rw [h]
    have := ih fun i ↦ f i.succ
    infer_instance

/-- Let `f i : M i → N i` be a finite nonempty family of localizations of modules at `S`. Then the
map `⨂[R] i, M i → ⨂[R] i, N i` is a localization at `S`. -/
instance isLocalizedModule_map {ι : Type x} [Finite ι] [Nonempty ι] {M : ι → Type v}
    {N : ι → Type w} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, AddCommMonoid (N i)]
    [∀ i, Module R (N i)] (f : ∀ i, M i →ₗ[R] N i) [∀ i, IsLocalizedModule S (f i)] :
    IsLocalizedModule S (map f) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain _ | n := n
  · exact (IsEmpty.false (e (Classical.arbitrary ι))).elim
  have h : map f = (reindex R N e).symm.toLinearMap ∘ₗ map (fun j ↦ f (e.symm j)) ∘ₗ
      (reindex R M e).toLinearMap :=
    LinearMap.ext fun x ↦ (LinearEquiv.eq_symm_apply _).mpr (map_reindex f e x).symm
  rw [h]
  have := isLocalizedModule_map_fin S n fun j ↦ f (e.symm j)
  infer_instance

end PiTensorProduct
