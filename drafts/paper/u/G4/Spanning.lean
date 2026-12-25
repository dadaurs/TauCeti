/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Spanning families and their maximal wedge products

Let `V` be a vector space of finite dimension `n` over a field, and `v` a family of vectors of `V`.
This file shows that `v` spans `V` exactly when some wedge product `v j₁ ∧ ⋯ ∧ v jₙ` of `n` members
of the family is nonzero. If `v` is the image of a basis under a linear map `f`, these wedge
products are the maximal minors, or Plücker coordinates, of `f`, and the statement says that `f` is
surjective exactly when one of them is nonzero.

## Main results

* `exteriorPower.exists_ιMulti_comp_ne_zero_iff`: a family of vectors spans a vector space of
  dimension `n` exactly when a wedge product of `n` of its members is nonzero.
-/

public section

namespace exteriorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- **Spanning families and wedge products.** A family of vectors spans a vector space of dimension
`n` exactly when the wedge product of some `n` of its members is nonzero. -/
theorem exists_ιMulti_comp_ne_zero_iff {n : ℕ} (hV : Module.finrank K V = n) {ι : Type*}
    (v : ι → V) :
    (∃ j : Fin n → ι, ιMulti K n (v ∘ j) ≠ 0) ↔ Submodule.span K (Set.range v) = ⊤ := by
  refine ⟨fun ⟨j, hj⟩ ↦ top_unique ?_, fun h ↦ ?_⟩
  · rw [← ((ιMulti_ne_zero_iff _).mp hj).span_eq_top_of_card_eq_finrank'
      ((Fintype.card_fin n).trans hV.symm)]
    exact Submodule.span_mono (Set.range_comp_subset_range j v)
  · -- A subfamily of `v` is a basis, so it has `n` members.
    obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' K v
    let b := Module.Basis.mk hli (hspan.trans h).ge
    let e := b.indexEquiv (Module.finBasisOfFinrankEq K V hV)
    exact ⟨a ∘ e.symm, (ιMulti_ne_zero_iff _).mpr (hli.comp _ e.symm.injective)⟩

end exteriorPower
