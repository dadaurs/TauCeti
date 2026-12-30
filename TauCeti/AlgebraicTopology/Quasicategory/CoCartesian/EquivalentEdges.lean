/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# CoCartesian edges and equivalences

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory. An edge of `X` which is equivalent
to a `p`-coCartesian edge is `p`-coCartesian (`SSet.Edge.IsCoCartesian.of_comp_eq_comp`). An edge
of `X` over an equivalence of `S` is the composite of an equivalence and an edge over an identity
(`SSet.Edge.exists_compStruct_of_isEquivalence_map`).

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.4.1.5 and 2.4.1.7 (dually).
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.Edge

open HomotopyCategory

variable {X S : SSet.{u}} {p : X ⟶ S} [CoCartesianFibration p] [S.Quasicategory]

/-- An edge which is equivalent to a coCartesian edge is coCartesian. -/
theorem IsCoCartesian.of_comp_eq_comp [X.Quasicategory] {x y x' y' : X _⦋0⦌} {f : Edge x y}
    (hf : f.IsCoCartesian p) {f' : Edge x' y'} {a : Edge x x'} {b : Edge y y'}
    (ha : a.IsEquivalence) (hb : b.IsEquivalence)
    (h : homMk f ≫ homMk b = homMk a ≫ homMk f') : f'.IsCoCartesian p := by
  obtain ⟨g, hg⟩ := homMk_surjective (homMk f ≫ homMk b)
  exact (ha.isCoCartesian p).right_of_compStruct
    (hf.of_compStruct (hb.isCoCartesian p) ((homMk_comp_homMk_eq_iff _ _ _).1 hg.symm).some)
    ((homMk_comp_homMk_eq_iff _ _ _).1 (h.symm.trans hg.symm)).some

/-- An edge over an equivalence is the composite of an equivalence and an edge over an identity. -/
theorem exists_compStruct_of_isEquivalence_map {x y : X _⦋0⦌} (f : Edge x y)
    (hf : (f.map p).IsEquivalence) :
    ∃ (x' : X _⦋0⦌) (h : Edge x x') (k : Edge x' y), h.IsEquivalence ∧
      p.app _ h.edge = p.app _ f.edge ∧ p.app _ k.edge = S.σ 0 (p.app _ y) ∧
      Nonempty (CompStruct h k f) := by
  obtain ⟨x', h, hh, hhf⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) (f.map p)
  rw [Edge.map_edge] at hhf
  obtain ⟨k, c, hc⟩ := hh.exists_compStruct f hhf.symm
  refine ⟨x', h, k, ?_, hhf, ?_, ⟨c⟩⟩
  · exact (isEquivalence_iff_isCoCartesian_and_isEquivalence_map h p).2
      ⟨hh, (Edge.isEquivalence_iff_of_edge_eq (e := h.map p) (e' := f.map p) hhf).2 hf⟩
  · rw [← c.d₀, δ_naturality_apply, hc, hhf]
    exact (S.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans (congrArg _ (f.map p).tgt_eq)

end SSet.Edge
