/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalConservative
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# CoCartesian edges under a Segal condition

Let `p : X ⟶ S` satisfy the Segal condition along a family of edges `s ⟶ r i`. An edge `x ⟶ y` of
`X` with target over `s` is coCartesian if its composites with the coCartesian edges `y ⟶ y' i` over
the edges `s ⟶ r i` are coCartesian. For symmetric monoidal quasicategories, a map to a tuple of
objects is coCartesian if its components are.

## Main results

* `SSet.IsSegalAlong.isCoCartesian_of_forall_comp`

## References

* J. Lurie, *Higher Algebra*, §2.1.
-/

public section

universe u v

open CategoryTheory Limits Simplicial

namespace SSet

open HomotopyCategory

variable {X S : SSet.{u}} [S.Quasicategory] {ι : Type v} {s : S _⦋0⦌}

/-- **CoCartesian edges are detected on Segal components.** -/
theorem IsSegalAlong.isCoCartesian_of_forall_comp {p : X ⟶ S} [CoCartesianFibration p]
    {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)]
    (hp : IsSegalAlong p e) {x y : X _⦋0⦌} (g : Edge x y) (hy : p.app _ y = s)
    {y' : ι → X _⦋0⦌} (c : ∀ i, Edge y (y' i)) (hc : ∀ i, (c i).IsCoCartesian p)
    (hce : ∀ i, ((c i).map p).edge = (e i).edge)
    (h : ∀ i, ∃ g' : Edge x (y' i), g'.IsCoCartesian p ∧
      homMk g ≫ homMk (c i) = homMk g') : g.IsCoCartesian p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  subst hy
  obtain ⟨z, a, ha, hag⟩ :=
    CoCartesianFibration.exists_isCoCartesian_lift (p := p) (x := x) (g.map p)
  replace hag : p.app _ a.edge = p.app _ g.edge := hag
  obtain ⟨k, σ, hσ⟩ := ha.exists_compStruct g hag.symm
  have hk : (k.map p).edge = S.σ 0 (p.app _ y) := by
    rw [Edge.map_edge, ← σ.d₀, δ_naturality_apply, hσ, hag]
    refine (δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) _).trans ?_
    exact congrArg (S.σ 0) (g.map p).tgt_eq
  refine ha.of_compStruct (Edge.IsEquivalence.isCoCartesian ?_ p) σ
  refine hp.isEquivalence_of_forall_square_of_map_eq k hk fun i ↦ ?_
  obtain ⟨g', hg', hgc⟩ := h i
  obtain ⟨d, hd⟩ := homMk_surjective (homMk k ≫ homMk (c i))
  refine ⟨_, _, d, c i, Edge.id _, ?_, hc i, hce i, Edge.isEquivalence_id _, ?_⟩
  · refine ha.right_of_compStruct hg' ((homMk_comp_homMk_eq_iff _ _ _).1 ?_).some
    rw [hd, ← hgc, ← homMk_comp_homMk σ, Category.assoc]
  · rw [hd, homMk_id, Category.comp_id]

end SSet
