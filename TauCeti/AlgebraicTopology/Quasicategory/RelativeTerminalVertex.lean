/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
public import TauCeti.AlgebraicTopology.Quasicategory.Fiber

/-!
# Relatively terminal vertices

Let `p : X ⟶ Y` be a map of simplicial sets. A vertex `x` of `X` is terminal over `Y`
(`SSet.IsTerminalVertexOver`) if every map `∂Δ[n + 1] ⟶ X` with last vertex `x` extends to
`Δ[n + 1]`, with any prescribed extension of its image in `Y`. If `Y` is a point, this says that `x`
is a terminal vertex. Relatively terminal vertices compose (`SSet.IsTerminalVertexOver.comp`), and a
vertex terminal over `Y` is terminal in its fibre
(`SSet.IsTerminalVertexOver.isTerminalVertex_fiber`). Hence two relatively
terminal vertices over the same vertex of `Y` are joined by an equivalence in the fibre (`SSet.IsTerminalVertexOver.exists_edge_isEquivalence`).

## References

* J. Lurie, *Higher Topos Theory*, Definition 4.3.1.1, where such vertices are the `p`-colimits of
  the empty diagram for the opposite map, and Proposition 4.3.1.5.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

variable {X Y Z : SSet.{u}}

/-- A vertex `x` of `X` is *terminal over `Y`* if every boundary with last vertex `x` can be filled
over every filling of its image in `Y`. -/
def IsTerminalVertexOver (p : X ⟶ Y) (x : X _⦋0⦌) : Prop :=
  ∀ ⦃n : ℕ⦄ (t : (∂Δ[n + 1] : SSet) ⟶ X) (b : Δ[n + 1] ⟶ Y),
    t.app _ (boundary.vertex n (Fin.last (n + 1))) = x → t ≫ p = ∂Δ[n + 1].ι ≫ b →
      ∃ l : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ p = b

/-- The definition of relatively terminal vertices, unfolded. -/
lemma isTerminalVertexOver_iff (p : X ⟶ Y) (x : X _⦋0⦌) :
    IsTerminalVertexOver p x ↔
      ∀ ⦃n : ℕ⦄ (t : (∂Δ[n + 1] : SSet) ⟶ X) (b : Δ[n + 1] ⟶ Y),
        t.app _ (boundary.vertex n (Fin.last (n + 1))) = x → t ≫ p = ∂Δ[n + 1].ι ≫ b →
          ∃ l : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ p = b :=
  Iff.rfl

/-- Every vertex is terminal over the target of an isomorphism. -/
lemma isTerminalVertexOver_of_isIso (p : X ⟶ Y) [IsIso p] (x : X _⦋0⦌) :
    IsTerminalVertexOver p x :=
  fun _ _ b _ w ↦ ⟨b ≫ inv p, by rw [← reassoc_of% w, IsIso.hom_inv_id, Category.comp_id], by simp⟩

namespace IsTerminalVertexOver

variable {p : X ⟶ Y} {x x' : X _⦋0⦌}

/-- Relatively terminal vertices compose. -/
theorem comp {q : Y ⟶ Z} (hx : IsTerminalVertexOver p x)
    (hy : IsTerminalVertexOver q (p.app _ x)) : IsTerminalVertexOver (p ≫ q) x := by
  intro n t b ht w
  obtain ⟨l, hl, hl'⟩ := hy (t ≫ p) b (by rw [NatTrans.comp_app_apply, ht])
    (by rw [Category.assoc, w])
  obtain ⟨m, hm, hm'⟩ := hx t l ht hl.symm
  exact ⟨m, hm, by rw [reassoc_of% hm', hl']⟩

/-- A relatively terminal vertex is terminal in its fibre. -/
theorem isTerminalVertex_fiber {y : Y _⦋0⦌} {z : (fiber p y : SSet) _⦋0⦌}
    (hz : IsTerminalVertexOver p z.val) : (fiber p y : SSet).IsTerminalVertex z := by
  rw [isTerminalVertex_iff_last_vertex]
  intro n σ₀ hσ₀
  obtain ⟨l, hl, hl'⟩ := hz (σ₀ ≫ (fiber p y).ι) (const y)
    (by rw [NatTrans.comp_app_apply, hσ₀]; rfl) (by simp)
  refine ⟨fiber.lift l p y hl', ?_⟩
  rw [← cancel_mono (fiber p y).ι, Category.assoc, fiber.lift_ι, hl]

/-- Two vertices which are terminal over `Y` and have the same image in `Y` are joined by an
equivalence whose image in `Y` is degenerate. -/
theorem exists_edge_isEquivalence [InnerFibration p] (hx : IsTerminalVertexOver p x)
    (hx' : IsTerminalVertexOver p x') (h : p.app _ x = p.app _ x') :
    ∃ e : X.Edge x x', e.IsEquivalence ∧ p.app _ e.edge = Y.σ 0 (p.app _ x') := by
  let z : (fiber p (p.app _ x') : SSet) _⦋0⦌ := ⟨x, (mem_fiber_iff _ _ _).2 (by simpa using h)⟩
  let z' : (fiber p (p.app _ x') : SSet) _⦋0⦌ := ⟨x', (mem_fiber_iff _ _ _).2 (by simp)⟩
  have hz : (fiber p (p.app _ x') : SSet).IsTerminalVertex z :=
    isTerminalVertex_fiber (z := z) hx
  have hz' : (fiber p (p.app _ x') : SSet).IsTerminalVertex z' :=
    isTerminalVertex_fiber (z := z') hx'
  obtain ⟨e⟩ := hz'.nonempty_edge z
  obtain ⟨I⟩ := hz.nonempty_invStruct hz' e
  refine ⟨(e.map (fiber p _).ι).ofEq rfl rfl,
    (Edge.isEquivalence_ofEq_iff rfl rfl).2 (I.isEquivalence.map _), ?_⟩
  refine (congrArg (p.app _) ((Edge.ofEq_edge _ _ _).trans (Edge.map_edge _ _))).trans ?_
  refine ((mem_fiber_iff _ _ _).1 e.edge.property).trans ?_
  rw [SimplicialObject.σ, Subsingleton.elim (SimplexCategory.σ 0)]

end IsTerminalVertexOver

end SSet
