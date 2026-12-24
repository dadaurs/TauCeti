/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The exchange property for subspaces

Mathlib has the exchange property of linear spans as `mem_span_insert_exchange`, for the span of a
set with one more vector. This file states it for a subspace `H` and the subspaces `H + ⟨x⟩`.

## Main results

* `Submodule.mem_sup_span_singleton_exchange`: if `x ∈ H + ⟨y⟩` and `x ∉ H`, then `y ∈ H + ⟨x⟩`.
-/

public section

namespace Submodule

/-- **The exchange property for a subspace and two vectors**: a vector of `H + ⟨y⟩` outside `H` can
replace `y`. -/
theorem mem_sup_span_singleton_exchange {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {H : Submodule K V} {x y : V} (hxy : x ∈ H ⊔ K ∙ y) (hx : x ∉ H) : y ∈ H ⊔ K ∙ x := by
  have h (z : V) : H ⊔ K ∙ z = span K (insert z H) := by
    rw [span_insert, span_eq, sup_comm]
  rw [h] at hxy ⊢
  exact mem_span_insert_exchange hxy (by rwa [span_eq])

end Submodule
