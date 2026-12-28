/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.RingShift
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The integral monomial basis

The weight decomposition gives a basis of the presented algebra as a
module over the base ring, compatibly with the weighted shift action.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

open Finsupp

variable (W : Type*) [CommRing W] (p : ℕ)

theorem linearCombination_read (z : ReesRing W p) :
    linearCombination W (monomial W p) (read W p z) = z := by
  induction z using monomial_induction W p with
  | term a i =>
    rw [map_smul, read_monomial, map_smul, linearCombination_single, one_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem read_linearCombination (c : ℤ →₀ W) :
    read W p (linearCombination W (monomial W p) c) = c := by
  have h : (read W p).comp (linearCombination W (monomial W p)) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i a
    rw [LinearMap.comp_apply, linearCombination_single, map_smul, read_monomial,
      Finsupp.smul_single, smul_eq_mul, mul_one, LinearMap.id_apply]
  exact DFunLike.congr_fun h c

/-- The normal form, with no restriction on torsion in the coefficient ring. -/
def normalForm : ReesRing W p ≃ₗ[W] (ℤ →₀ W) :=
  LinearEquiv.ofLinearMap (read W p) (linearCombination W (monomial W p))
    (LinearMap.ext (read_linearCombination W p)) (LinearMap.ext (linearCombination_read W p))

theorem normalForm_apply (z : ReesRing W p) : normalForm W p z = read W p z := by rfl

/-- A basis consisting of one monomial in each integer degree. -/
def basis : Module.Basis ℤ W (ReesRing W p) :=
  Module.Basis.ofRepr (normalForm W p)

@[simp]
theorem basis_apply (i : ℤ) : basis W p i = monomial W p i := by
  apply (basis W p).repr.injective
  rw [Module.Basis.repr_self]
  exact (read_monomial W p i).symm

theorem free : Module.Free W (ReesRing W p) :=
  Module.Free.of_basis (basis W p)

theorem smul_monomial_injective (i : ℤ) :
    Function.Injective (fun a : W ↦ a • monomial W p i) := by
  intro a b h
  have he := congrArg (fun z ↦ read W p z i) h
  simpa [Finsupp.smul_single] using he

end TauCeti.Prismatic.Gauge
