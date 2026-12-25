/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
import TauCeti.Algebra.Module.PseudoCoherent.RegularSequence
import TauCeti.LinearAlgebra.Exact

/-!
# Projective modules over the quotient by a regular element

Let `R` be a commutative ring, `x ∈ R` and `M` an `m`-fpd `R`-module on which `x` is a
nonzerodivisor (`TauCeti.Module.IsFPD`). Then `M ⧸ x M` is `(m + 1)`-fpd over `R`. This file shows
the same for the reduction modulo `x` of a quotient `Q` of `M`, if it is projective over `R ⧸ (x)`:
it is then a direct summand of `M ⧸ x M`. It is not assumed that `x` is a nonzerodivisor of `R`.

## Main results

* `TauCeti.Module.IsFPD.quotient_span_singleton_tensor`: for `M → Q` surjective and
  `(R ⧸ (x)) ⊗ Q` projective over `R ⧸ (x)`, the `R`-module `(R ⧸ (x)) ⊗ Q` is `(m + 1)`-fpd.
-/

public section

open scoped TensorProduct

namespace TauCeti.Module

variable {R : Type*} [CommRing R] {M Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup Q]
  [Module R Q] {m : ℕ}

/-- **Reductions of quotients modulo a regular element.** Let `M` be `m`-fpd and `x` a
nonzerodivisor on `M`. If the reduction modulo `x` of a quotient `Q` of `M` is projective over
`R ⧸ (x)`, then it is `(m + 1)`-fpd over `R`. -/
theorem IsFPD.quotient_span_singleton_tensor (h : IsFPD R M m) {x : R} (hx : IsSMulRegular M x)
    {f : M →ₗ[R] Q} (hf : Function.Surjective f)
    [Module.Projective (R ⧸ Ideal.span {x}) ((R ⧸ Ideal.span {x}) ⊗[R] Q)] :
    IsFPD R ((R ⧸ Ideal.span {x}) ⊗[R] Q) (m + 1) := by
  -- The reduction of `f` is a split surjection from `M ⧸ x M`.
  have hg := LinearMap.baseChange_surjective (R ⧸ Ideal.span {x}) hf
  obtain ⟨e, -⟩ := (LinearMap.exact_subtype_ker_map _).exists_linearEquiv_prod_of_projective
    (Submodule.injective_subtype _) hg
  have hM : IsFPD R ((R ⧸ Ideal.span {x}) ⊗[R] M) (m + 1) :=
    (h.quotSMulTop hx).of_equiv <|
      (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x ⊤).symm).trans
        (TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {x})).symm
  exact (IsFPD.prod_iff.mp (hM.of_equiv (e.restrictScalars R))).2

end TauCeti.Module
