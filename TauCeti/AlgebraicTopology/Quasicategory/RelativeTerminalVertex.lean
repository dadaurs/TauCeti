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
terminal vertices over the same vertex of `Y` are joined by an equivalence in the fibre
(`SSet.IsTerminalVertexOver.exists_edge_isEquivalence`).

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
theorem exists_edge_isEquivalence (hx : IsTerminalVertexOver p x)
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

/-- Every edge in `Y` from the image of a vertex to the image of a vertex which is terminal over `Y`
lifts to `X`. -/
lemma exists_edge_map_eq (hx : IsTerminalVertexOver p x) {y : X _⦋0⦌}
    (e : Y.Edge (p.app _ y) (p.app _ x)) : ∃ e' : X.Edge y x, e'.map p = e := by
  have hι (j : Fin 2) : boundary.ι j ≫ boundary.descOne y x = yonedaEquiv.symm (![x, y] j) := by
    fin_cases j
    · exact boundary.ι_zero_comp_descOne y x
    · exact boundary.ι_one_comp_descOne y x
  obtain ⟨l, hl, hl'⟩ := hx (boundary.descOne y x) (yonedaEquiv.symm e.edge) (by
    have h := boundary.map_const_yonedaEquiv_ι (n := 0) (0 : Fin 2) (Fin.last 0)
    rw [Fin.succAbove_zero, Fin.succ_last] at h
    rw [← h, NatTrans.naturality_apply, ← yonedaEquiv_comp, hι, Equiv.apply_symm_apply,
      Fin.last_zero, SimplexCategory.const_eq_id, op_id, X.map_id, id_apply]
    rfl) ((boundary.eq_ι_comp_iff _ _).2 fun j ↦ by
      rw [reassoc_of% (hι j), Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
      fin_cases j
      · exact e.tgt_eq.symm
      · exact e.src_eq.symm)
  have h (j : Fin 2) : X.δ j (yonedaEquiv l) = ![x, y] j := by
    rw [← (boundary.eq_ι_comp_iff _ _).1 hl.symm, hι, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (yonedaEquiv l) (h 1) (h 0), Edge.ext ?_⟩
  refine (yonedaEquiv_comp _ _).symm.trans ?_
  rw [hl', Equiv.apply_symm_apply]

/-- A triangle whose last vertex is terminal over `Y` is filled by a `2`-simplex as soon as its
image in `Y` is. -/
lemma nonempty_compStruct (hx : IsTerminalVertexOver p x) {x₀ x₁ : X _⦋0⦌} (e₀₁ : X.Edge x₀ x₁)
    (e₁₂ : X.Edge x₁ x) (e₀₂ : X.Edge x₀ x)
    (c : Edge.CompStruct (e₀₁.map p) (e₁₂.map p) (e₀₂.map p)) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  let v : Fin 3 → X _⦋1⦌ := ![e₁₂.edge, e₀₂.edge, e₀₁.edge]
  have hf : boundary.IsCompatible (fun j ↦ yonedaEquiv.symm (v j)) :=
    boundary.isCompatible_edges e₀₁ e₁₂ e₀₂
  obtain ⟨l, hl, -⟩ := hx hf.desc (yonedaEquiv.symm c.simplex) (by
    have h := boundary.map_const_yonedaEquiv_ι (n := 1) (0 : Fin 3) (Fin.last 1)
    rw [Fin.succAbove_zero, Fin.succ_last] at h
    rw [← h, NatTrans.naturality_apply, ← yonedaEquiv_comp, hf.ι_desc, Equiv.apply_symm_apply,
      show (Fin.last 1 : Fin 2) = 1 by simp, ← SimplexCategory.δ_zero_eq_const]
    exact e₁₂.tgt_eq) ((boundary.eq_ι_comp_iff _ _).2 fun j ↦ by
      rw [reassoc_of% hf.ι_desc, Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
      fin_cases j
      · exact c.d₀.symm
      · exact c.d₁.symm
      · exact c.d₂.symm)
  have h (j : Fin 3) : X.δ j (yonedaEquiv l) = v j := by
    rw [← (boundary.eq_ι_comp_iff _ _).1 hl.symm, hf.ι_desc, Equiv.apply_symm_apply]
  exact ⟨Edge.CompStruct.mk (yonedaEquiv l) (h 2) (h 0) (h 1)⟩

/-- For a vertex `x` which is terminal over `Y`, the maps `y ⟶ x` in the homotopy category of `X`
are the maps `p y ⟶ p x` in the homotopy category of `Y`. -/
theorem bijective_mapHomotopyCategory_map [Quasicategory X] [Quasicategory Y]
    (hx : IsTerminalVertexOver p x) (y : X _⦋0⦌) :
    Function.Bijective fun f : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x ↦
      (mapHomotopyCategory p).map f := by
  refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := HomotopyCategory.homMk_surjective f
    obtain ⟨g, rfl⟩ := HomotopyCategory.homMk_surjective g
    simp only [mapHomotopyCategory_map_homMk] at h
    obtain ⟨c⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff ((Edge.id y).map p) (f.map p)
      (g.map p)).1 (by
        rw [← h, ← mapHomotopyCategory_map_homMk, HomotopyCategory.homMk_id,
          CategoryTheory.Functor.map_id]
        exact Category.id_comp _)
    obtain ⟨c'⟩ := hx.nonempty_compStruct (Edge.id y) f g c
    rw [← HomotopyCategory.homMk_comp_homMk c', HomotopyCategory.homMk_id, Category.id_comp]
  · obtain ⟨e, rfl⟩ := HomotopyCategory.homMk_surjective (X := Y) g
    obtain ⟨e', rfl⟩ := hx.exists_edge_map_eq e
    exact ⟨HomotopyCategory.homMk e', mapHomotopyCategory_map_homMk _ _⟩

end IsTerminalVertexOver

end SSet
