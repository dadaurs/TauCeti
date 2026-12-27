/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge

/-!
# The identity vertex of a slice

For a vertex `x` of a simplicial set `C`, the identity of `x` is a vertex `SSet.slice.idVertex x`
of the slice `C_{/x}`. In a quasicategory it is terminal (`SSet.slice.isTerminalVertex_idVertex`).
This is dual to `SSet.coslice.isInitialVertex_idVertex`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.12.4.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet.slice

variable {C : SSet.{u}}

/-- The vertex of the slice `C_{/x}` given by the identity of `x`. -/
noncomputable def idVertex (x : C _⦋0⦌) : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌ :=
  objEquiv.symm ⟨const x, comp_const ..⟩

/-- The cone given by the identity vertex is the constant map at `x`. -/
@[simp]
lemma objEquiv_idVertex_coe (x : C _⦋0⦌) : (objEquiv (idVertex x)).val = const x := by
  rw [idVertex, Equiv.apply_symm_apply]

/-- The identity vertex of a slice lies over the base vertex. -/
-- Not `@[simp]`: `SSet.slice.π_app` rewrites the left-hand side.
lemma π_app_idVertex (x : C _⦋0⦌) : (π _).app _ (idVertex x) = x := by
  rw [π_app, objEquiv_idVertex_coe, comp_const, yonedaEquiv_const]

/-- The map classifying the identity vertex corresponds to the constant map at `x`. -/
lemma const_idVertex (x : C _⦋0⦌) : (const (idVertex x) : Δ[0] ⟶ _) =
    homEquiv.symm ⟨const x, comp_const ..⟩ := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_const]
  apply objEquiv.injective
  apply Subtype.ext
  rw [objEquiv_idVertex_coe, objEquiv_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The identity vertex is terminal in the slice of a quasicategory. -/
theorem isTerminalVertex_idVertex [Quasicategory C] (x : C _⦋0⦌) :
    IsTerminalVertex (idVertex x) := by
  rw [← isLimit_iff, isLimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id x)
  rw [edge_edge, objEquiv_idVertex_coe, comp_const, comp_const, Edge.id_edge,
    σ_zero_eq_yonedaEquiv_const]

end SSet.slice
