/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Length
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop

/-!
# Lengths of the quotients `P ⧸ a P`

Let `K ≤ P` be submodules of a module `M` over a commutative ring, and let `a` be a scalar. This
file computes the length of `P ⧸ a P` from the lengths of `M ⧸ K` and `M ⧸ a K` and that of the
kernel of multiplication by `a` from `P ⧸ K` to `M ⧸ a K`. This kernel is the intersection of
`P ⧸ K` with the kernel of `a : M ⧸ K → M ⧸ a K`. So if `K` is fixed and `M ⧸ K` has finite length,
then the length of `P ⧸ a P`, for varying `P`, is determined by the position of `P ⧸ K` with respect
to a fixed submodule of `M ⧸ K`.

For submodules `X` and `Y` of `M`, the quotient `X ⧸ (X ⊓ Y)` is written `↥X ⧸ Y.comap X.subtype`.

## Main results

* `TauCeti.length_quotient_smul_top_add_length_quotient`: for `K ≤ P`, the lengths of `P ⧸ a P` and
  `M ⧸ K` add up to those of `M ⧸ a K` and of `{x ∈ P | a x ∈ a K} ⧸ K`.
-/

public section

namespace TauCeti

open scoped Pointwise

/-- For submodules `K ≤ P` of `M` and a scalar `a`, the lengths of `P ⧸ a P` and `M ⧸ K` add up to
those of `M ⧸ a K` and of `{x ∈ P | a x ∈ a K} ⧸ K`, the kernel of multiplication by `a` from
`P ⧸ K` to `M ⧸ a K`. The lengths may be infinite. -/
theorem length_quotient_smul_top_add_length_quotient {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (a : R) {K P : Submodule R M} (h : K ≤ P) :
    Module.length R (↥P ⧸ a • (⊤ : Submodule R P)) + Module.length R (M ⧸ K) =
      Module.length R (M ⧸ a • K) +
        Module.length R (↥(P ⊓ (a • K).comap (a • LinearMap.id)) ⧸
          K.comap (P ⊓ (a • K).comap (a • LinearMap.id)).subtype) := by
  -- Both sides are the sum of the lengths of `P ⧸ a P`, `M ⧸ P`, `a P ⧸ a K` and of the kernel.
  have hP := length_quotient_smul_eq_length_quotient_smul_top_add (Ideal.span {a}) P
  rw [Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul] at hP
  have hK : K ≤ P ⊓ (a • K).comap (a • LinearMap.id) :=
    le_inf h (Submodule.map_le_iff_le_comap.1 (Submodule.map_lsmul_eq_smul K a).le)
  have hker : Module.length R (↥(a • P) ⧸ (a • K).comap (a • P).subtype) =
      Module.length R (↥P ⧸ ((a • K).comap (a • LinearMap.id)).comap P.subtype) :=
    (((a • LinearMap.id).submoduleMap P).length_quotient_comap_of_surjective
      (LinearMap.submoduleMap_surjective _ P) _).symm
  rw [length_quotient_eq_length_quotient_comap_subtype_add h,
    length_quotient_comap_subtype_eq_add hK inf_le_left, Submodule.comap_inf,
    Submodule.comap_subtype_self, top_inf_eq, ← hker,
    length_quotient_eq_length_quotient_comap_subtype_add (smul_mono_right a h), hP]
  abel

end TauCeti
