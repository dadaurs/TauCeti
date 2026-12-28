/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.MultinerveBisimplicial
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.TransformationFactorization
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.TruncatedTransformation

/-!
# The gluing theorem for cartesian multinerves of a quasicategory

Let `C` be a quasicategory with pullbacks and let `E₁` and `E₂` be geometric setups on `C`
contained in a geometric setup `E₀`. Suppose that every edge of `E₀` is an edge of `E₂` followed by
an edge of `E₁`, and that every edge in `E₁ ∩ E₂` is `n`-truncated for some `n`. Let `E k`, for `k`
in a finite set `κ`, be classes of edges stable under base change along `E₁`. We prove that the map

`δ*_{k,L} C^cart_{E₁,E₂,E₃,…,E_k} ⟶ δ*_{k-1,L} C^cart_{E₀,E₃,…,E_k}`

is a weak categorical equivalence, for every set `L` of reversed directions among those in `κ`.
This is the theorem of Liu and Zheng on cartesian multinerves, for a quasicategory with pullbacks
and admissible classes `E₁` and `E₂`.

The two simplicial sets are the diagonals of bisimplicial sets whose rows are simplicial sets of
cartesian transformations between cartesian multigrids of a fixed size in the directions of `κ`.
The gluing theorem for two directions, in the quasicategory of diagrams on the multi-indices, shows
that the map is an equivalence on every row, hence on diagonals.

## Main results

* `SSet.weakCategoricalEquivalences_cartesianMultinerveDiagonal`: the gluing theorem.
* `SSet.cartesianMultinerveDiagonal_isEquivalence_hoFunctor`: its form for the homotopy categories
  of diagrams.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Theorem 5.4.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite CategoryTheory.nerve TauCeti

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {κ : Type u} [Finite κ] {E₀ E₁ E₂ : Set (C _⦋1⦌)}
  {E : κ → Set (C _⦋1⦌)} (L : Set κ) (hC : IsGeometricSetup C Set.univ)
  (hE₀ : IsGeometricSetup C E₀) (hE₁ : IsGeometricSetup C E₁) (hE₂ : IsGeometricSetup C E₂)
  (h₁₀ : E₁ ⊆ E₀) (h₂₀ : E₂ ⊆ E₀) (hE : ∀ k, IsBaseChangeStableAlong (E k) E₁)
  (htr : ∀ e ∈ E₁ ∩ E₂, ∃ l, e ∈ truncatedEdges C l)
  (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E₀ → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
    (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E₂ ∧ p.edge ∈ E₁)

omit [Finite κ] in
include hC htr in
/-- Cartesian transformations between diagrams on finitely many objects are truncated if their
components are. -/
lemma exists_mem_truncatedEdges_of_mem_cartesianEdges {Q : Type u} [PartialOrder Q] [Finite Q]
    {α : ((ihom (nerve Q)).obj C) _⦋1⦌}
    (hα : α ∈ cartesianEdges (nerve Q) E₁ ∩ cartesianEdges (nerve Q) E₂) :
    ∃ l, α ∈ truncatedEdges ((ihom (nerve Q)).obj C) l := by
  choose l hl using fun x : Q ↦ htr _ ⟨hα.1.1 (vert x), hα.2.1 (vert x)⟩
  obtain ⟨N, hN⟩ := Finite.exists_le l
  refine ⟨N, mem_truncatedEdges_of_forall_evalAt hC N fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  exact truncatedEdges_mono (hN x) (hl x)

include hE₁ hE₂ hE htr hfac in
/-- **The gluing theorem for cartesian multinerves of a quasicategory.** Let `C` be a quasicategory
with pullbacks, and let `E₁` and `E₂` be geometric setups contained in a geometric setup `E₀`, such
that every edge of `E₀` is an edge of `E₂` followed by one of `E₁` and every edge in `E₁ ∩ E₂` is
`n`-truncated for some `n`. Let `E k` be finitely many classes of edges stable under base change
along `E₁`. Then restriction to the diagonal of the first two directions
`δ*_{k,L} C^cart_{E₁,E₂,E₃,…,E_k} ⟶ δ*_{k-1,L} C^cart_{E₀,E₃,…,E_k}`
is a weak categorical equivalence, for every set `L` of reversed directions.

By `SSet.isGeometricSetup_of_factorization` it suffices to know of `E₀` that it is closed under
composition. -/
theorem weakCategoricalEquivalences_cartesianMultinerveDiagonal :
    weakCategoricalEquivalences (cartesianMultinerveDiagonal L E hC hE₀ h₁₀ h₂₀) := by
  have h : weakCategoricalEquivalences (cartesianMultinerveToSquares L E₁ E₂ E hC ≫
      (SimplicialObject.diag _).map (multigridSquaresToBase L E hC hE₀ h₁₀ h₂₀)) := by
    refine weakCategoricalEquivalences.comp_mem _ _ (weakCategoricalEquivalences.of_isIso _)
      (.diag_map _ fun k ↦ ?_)
    have : Finite (MultiIndex L k.unop.len) :=
      inferInstanceAs (Finite (κ → Fin (k.unop.len + 1)))
    have hC' := isGeometricSetup_univ_ihom (nerve (MultiIndex L k.unop.len)) hC
    exact weakCategoricalEquivalences_cartesianGridOn (isGeometricSetup_univ_iff.1 hC')
      (isGeometricSetup_cartesianEdges _ hC hE₁) (isGeometricSetup_cartesianEdges _ hC hE₂)
      (fun x y e he hy ↦ by
        have := IsCartesianMultigrid.of_mem_cartesianEdges hE he
          (by rw [e.tgt_eq]; exact hy)
        rwa [e.src_eq] at this)
      (fun _ ↦ exists_mem_truncatedEdges_of_mem_cartesianEdges hC htr)
      (isGeometricSetup_cartesianEdges _ hC hE₀) (cartesianEdges_mono h₁₀)
      (cartesianEdges_mono h₂₀)
      (exists_factorization_cartesianEdges_nerve hC hE₁ hE₂ hfac)
  rw [cartesianMultinerveToSquares_comp_diag_map] at h
  exact weakCategoricalEquivalences.of_postcomp _ _ (weakCategoricalEquivalences.of_isIso _) h

include hE₁ hE₂ hE htr hfac in
/-- **The gluing theorem for cartesian multinerves of a quasicategory**, in terms of diagrams: under
the hypotheses of `weakCategoricalEquivalences_cartesianMultinerveDiagonal`, restriction along
`δ*_{k,L} C^cart_{E₁,E₂,E₃,…,E_k} ⟶ δ*_{k-1,L} C^cart_{E₀,E₃,…,E_k}` is an equivalence on homotopy
categories of diagrams in every quasicategory. -/
theorem cartesianMultinerveDiagonal_isEquivalence_hoFunctor (Q : SSet.{u}) [Q.Quasicategory] :
    (hoFunctor.map ((MonoidalClosed.pre
      (cartesianMultinerveDiagonal L E hC hE₀ h₁₀ h₂₀)).app Q)).toFunctor.IsEquivalence :=
  (weakCategoricalEquivalences_iff _).mp
    (weakCategoricalEquivalences_cartesianMultinerveDiagonal L hC hE₀ hE₁ hE₂ h₁₀ h₂₀ hE htr hfac) Q

end SSet
