/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Finite intersections of affine opens over an affine open of the base

If the diagonal of a morphism `f : X ⟶ Y` is affine, for example if `f` is separated, then the
intersection of finitely many affine opens of `X` which are mapped into one affine open of `Y` is
affine. So the terms of the Čech complex of a finite affine cover of `f ⁻¹ᵁ V`, for `V` an affine
open of `Y`, are sections over affine opens.

This is the relative form of Mathlib's `AlgebraicGeometry.IsAffineOpen.iInf`, which asks for an
affine diagonal of `X` over the terminal scheme. A scheme which is separated over a non-separated
base satisfies the relative condition only.

## Main results

* `AlgebraicGeometry.IsAffineOpen.iInf_of_le_preimage`: the intersection of a finite nonempty family
  of affine opens contained in `f ⁻¹ᵁ V` is affine.

## References

* The Stacks Project, *Schemes*, Section *Separation axioms*, for the intersection of two affine
  opens.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- **Finite intersections of affine opens over an affine open.** Let `f : X ⟶ Y` be a morphism with
affine diagonal, for example a separated morphism, and `V` an affine open of `Y`. The intersection
of a finite nonempty family of affine opens of `X` which are contained in `f ⁻¹ᵁ V` is affine. -/
theorem IsAffineOpen.iInf_of_le_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom (pullback.diagonal f)] {V : Y.Opens} (hV : IsAffineOpen V) {κ : Type*} [Finite κ]
    [Nonempty κ] {U : κ → X.Opens} (hU : ∀ k, IsAffineOpen (U k)) (hUV : ∀ k, U k ≤ f ⁻¹ᵁ V) :
    IsAffineOpen (⨅ k, U k) := by
  have := Fintype.ofFinite κ
  have h : IsAffineOpen (Finset.univ.inf' Finset.univ_nonempty U) ∧
      Finset.univ.inf' Finset.univ_nonempty U ≤ f ⁻¹ᵁ V :=
    Finset.inf'_induction (p := fun W ↦ IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ V) _ _
      (fun W hW W' hW' ↦ ⟨isAffineHom_diagonal_iff.mp ‹_› V hV W hW.2 W' hW'.2 hW.1 hW'.1,
        inf_le_left.trans hW.2⟩) fun k _ ↦ ⟨hU k, hUV k⟩
  rw [Finset.inf'_eq_inf, Finset.inf_univ_eq_iInf] at h
  exact h.1

end AlgebraicGeometry
