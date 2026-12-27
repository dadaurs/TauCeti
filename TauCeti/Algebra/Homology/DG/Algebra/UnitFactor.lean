/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.RingTheory.GradedAlgebra.Rescale

/-!
# Correcting a scalar factor in a morphism of differential graded algebras

Suppose a graded algebra map intertwines the two differentials up to a
fixed scalar. If this scalar is the value at one of an additive character,
rescaling the degree-`i` component by the value at `i` gives a morphism
commuting with the differentials. A unit always admits such a character.

This applies to a change of generator of a principal ideal in the
construction of a Bockstein differential.
-/

public noncomputable section

namespace TauCeti

open TauCeti.GradedAlgebra

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {d : A →ₗ[R] A} {e : B →ₗ[R] B}

namespace GradedAlgebra

/-- An additive character of the integers given by powers of a unit. -/
@[expose] def unitPowers (u : Rˣ) : AddChar ℤ R where
  toFun n := ↑(u ^ n)
  map_zero_eq_one' := by simp
  map_add_eq_mul' i j := by rw [zpow_add, Units.val_mul]

@[simp] theorem unitPowers_apply (u : Rˣ) (i : ℤ) : unitPowers u i = ↑(u ^ i) := rfl

theorem rescale_unitPowers_inv (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (u : Rˣ)
    (x : A) : rescale 𝒜 (unitPowers u⁻¹) (rescale 𝒜 (unitPowers u) x) = x := by
  have h : unitPowers u⁻¹ * unitPowers u = 1 := by
    ext n
    simp [← Units.val_mul]
  rw [← rescale_mul_apply, h, map_one]
  rfl

theorem rescale_unitPowers_bijective (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (u : Rˣ) :
    Function.Bijective (rescale 𝒜 (unitPowers u)) :=
  ⟨(Function.LeftInverse.injective (rescale_unitPowers_inv 𝒜 u)),
    (Function.RightInverse.surjective (fun x ↦ by
      simpa only [inv_inv] using rescale_unitPowers_inv 𝒜 u⁻¹ x))⟩

end GradedAlgebra

namespace DGAlgHom

variable (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ e)
  (f : 𝒜 →ₐᵍ[R] ℬ) (u : Rˣ) (hf : ∀ x, e (f x) = (u : R) • f (d x))

include hA hf in
theorem rescale_commutes (x : A) :
    e (rescale ℬ (unitPowers u) (f x)) = rescale ℬ (unitPowers u) (f (d x)) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | homogeneous x =>
    erw [rescale_of_mem ℬ _ (f.map_mem x.property),
      rescale_of_mem ℬ _ (f.map_mem (hA.map_mem x.property)), map_smul, hf,
      AddChar.map_add_eq_mul, unitPowers_apply _ 1, zpow_one, mul_smul]
    rfl

/-- Correct a unit discrepancy in the compatibility of a graded map with differentials. -/
@[expose] def ofUnitFactor : DGAlgHom hA hB where
  toGradedAlgHom := (rescale ℬ (unitPowers u)).comp f
  map_d' := rescale_commutes hA f u hf

theorem ofUnitFactor_apply {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    ofUnitFactor hA hB f u hf x = ((u ^ i : Rˣ) : R) • f x :=
  rescale_of_mem ℬ _ (f.map_mem hx)

theorem ofUnitFactor_bijective_iff :
    Function.Bijective (ofUnitFactor hA hB f u hf) ↔ Function.Bijective f :=
  Function.Bijective.of_comp_iff' (rescale_unitPowers_bijective ℬ u) f

end DGAlgHom

end TauCeti
