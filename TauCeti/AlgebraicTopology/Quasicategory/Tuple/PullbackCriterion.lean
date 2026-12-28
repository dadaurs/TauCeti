/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.GeometricSetup

/-!
# A criterion for pullback squares of tuples

Let `τ` be a square of tuples of objects of a quasicategory whose horizontal edges lie over
isomorphisms of finite pointed sets, the lower one having its components in the class `E` of a
geometric setup, and whose vertical edges have equivalences as components and send distinct entries
to distinct entries. If every entry of the upper right corner comes from the lower right one, then
`τ` is a pullback square (`SSet.tuple.isPullbackSquare_of_component`). More generally, it suffices
that the upper horizontal edge has equivalences as components at the other entries
(`SSet.tuple.isPullbackSquare_of_component_or`). For instance, restricting a
map of tuples to some of its entries gives a pullback square.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.4.1.5.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TauCeti

namespace SSet

/-- A square over the cospan of a pullback square is a pullback square if every comparison edge
between them is an equivalence. -/
lemma IsPullbackSquare.of_isEquivalence {X : SSet.{u}} [Quasicategory X]
    {σ τ : Δ[1] ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ)
    (h₁ : (square.edgeFst τ 1).edge = (square.edgeFst σ 1).edge)
    (h₂ : (square.edgeSnd τ 1).edge = (square.edgeSnd σ 1).edge)
    {v w a b : X _⦋0⦌} {u : X.Edge v a} {u' : X.Edge v b} {p : X.Edge w a} {p' : X.Edge w b}
    (hu : (square.edgeFst τ 0).edge = u.edge) (hu' : (square.edgeSnd τ 0).edge = u'.edge)
    (hp : (square.edgeFst σ 0).edge = p.edge) (hp' : (square.edgeSnd σ 0).edge = p'.edge)
    (h : ∀ e : X.Edge v w, Edge.CompStruct e p u → Edge.CompStruct e p' u' → e.IsEquivalence) :
    IsPullbackSquare τ := by
  have hq := (square.cospan_def τ).symm.trans (square.cospan_eq_of_edge_eq h₁ h₂)
  let d : (slice (square.cospan σ)) _⦋0⦌ := slice.objEquiv.symm ⟨square.coneIso.hom ≫ τ, hq⟩
  have hσ' := (isPullbackSquare_iff σ).1 hσ
  obtain ⟨η⟩ := slice.IsLimit.nonempty_edge hσ' d
  obtain ⟨e, he', ⟨t⟩, ⟨t'⟩⟩ := square.exists_compStruct_of_edge η (square.objEquiv_cone σ)
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) hu hu' hp hp'
  refine (isPullbackSquare_iff_isLimit (square.cospan_eq_of_edge_eq h₁ h₂)).2 ?_
  refine (slice.IsLimit.isLimit_iff_isEquivalence_map_π hσ' η).2 ?_
  exact (Edge.isEquivalence_iff_of_edge_eq he').1 (h e t t')

/-- The two composites of a square agree. -/
lemma square.exists_compStruct_diagonal {X : SSet.{u}} (s : Δ[1] ⊗ Δ[1] ⟶ X) :
    ∃ k : X.Edge (square.vertex s 0 0) (square.vertex s 1 1),
      Nonempty (Edge.CompStruct (square.edgeFst s 0) (square.edgeSnd s 1) k) ∧
        Nonempty (Edge.CompStruct (square.edgeSnd s 0) (square.edgeFst s 1) k) := by
  let p (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ i)
  have key (i j : Fin 2) (l : Fin 3) (f g : Δ[1] ⟶ (Δ[1] : SSet.{u}))
      (hf : ∀ a, Δ[1].δ l (p i) a = yonedaEquiv f a)
      (hg : ∀ a, Δ[1].δ l (p j) a = yonedaEquiv g a) :
      X.δ l (s.app _ (p i, p j)) = yonedaEquiv (CartesianMonoidalCategory.lift f g ≫ s) := by
    rw [← δ_naturality_apply, yonedaEquiv_comp]
    exact congrArg (s.app _) (Prod.ext (stdSimplex.ext _ _ hf) (stdSimplex.ext _ _ hg))
  let k : X.Edge (square.vertex s 0 0) (square.vertex s 1 1) :=
    .mk (yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) ≫ s))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
          Category.comp_id, square.vertex_def]
        rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
          Category.comp_id, square.vertex_def]
        rfl)
  let c (i : Fin 2) : Δ[1] ⟶ (Δ[1] : SSet.{u}) := const (stdSimplex.const 1 i _)
  exact ⟨k, ⟨.mk (s.app _ (p 1, p 0))
      ((key 1 0 2 (𝟙 _) (c 0) (fun a ↦ by fin_cases a <;> rfl)
        fun a ↦ by fin_cases a <;> rfl).trans (square.edgeFst_edge s 0).symm)
      ((key 1 0 0 (c 1) (𝟙 _) (fun a ↦ by fin_cases a <;> rfl)
        fun a ↦ by fin_cases a <;> rfl).trans (square.edgeSnd_edge s 1).symm)
      (key 1 0 1 (𝟙 _) (𝟙 _) (fun a ↦ by fin_cases a <;> rfl) fun a ↦ by fin_cases a <;> rfl)⟩,
    ⟨.mk (s.app _ (p 0, p 1))
      ((key 0 1 2 (c 0) (𝟙 _) (fun a ↦ by fin_cases a <;> rfl)
        fun a ↦ by fin_cases a <;> rfl).trans (square.edgeSnd_edge s 0).symm)
      ((key 0 1 0 (𝟙 _) (c 1) (fun a ↦ by fin_cases a <;> rfl)
        fun a ↦ by fin_cases a <;> rfl).trans (square.edgeFst_edge s 1).symm)
      (key 0 1 1 (𝟙 _) (𝟙 _) (fun a ↦ by fin_cases a <;> rfl) fun a ↦ by fin_cases a <;> rfl)⟩⟩

namespace tuple

open finPointedOp

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- **A criterion for pullback squares of tuples.** Every entry of the upper right corner comes from
the lower right one, or the component of the upper horizontal edge at it is an equivalence. -/
theorem isPullbackSquare_of_component_or (hE : IsGeometricSetup C E) {τ : Δ[1] ⊗ Δ[1] ⟶ tuple C}
    (h₁ : (square.edgeFst τ 1).edge ∈ edges E)
    (h₀ : (Edge.mk' ((proj C).app _ (square.edgeFst τ 0).edge)).IsEquivalence)
    (hg : ∀ w w', IsValid ((proj C).app _ (square.vertex τ 1 1)) w →
      IsValid ((proj C).app _ (square.vertex τ 1 1)) w' →
      edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) w =
        edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) w' →
      edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) w ≠ 0 → w = w')
    (hs : ∀ a, IsValid ((proj C).app _ (square.vertex τ 1 0)) a → a ≠ 0 →
      (∃ w, edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) w = a) ∨
        ∀ h, (Edge.mk' (component (square.edgeFst τ 0).edge a h)).IsEquivalence)
    (hc₁ : ∀ a h, (Edge.mk' (component (square.edgeSnd τ 1).edge a h)).IsEquivalence)
    (hc₀ : ∀ a h, (Edge.mk' (component (square.edgeSnd τ 0).edge a h)).IsEquivalence) :
    IsPullbackSquare τ := by
  obtain ⟨s, h₂, h₃, h₄, hs', h₆, h₅, -⟩ := exists_isPullbackSquare_of_edge hE (square.edgeSnd τ 1)
    (square.edgeFst τ 1) h₁ hg
  let p : (tuple C).Edge (square.vertex s 0 0) (square.vertex τ 1 0) :=
    (square.edgeFst s 0).ofEq rfl
      (by rw [← (square.edgeSnd s 1).src_eq, h₂, (square.edgeSnd τ 1).src_eq])
  let p' : (tuple C).Edge (square.vertex s 0 0) (square.vertex τ 0 1) :=
    (square.edgeSnd s 0).ofEq rfl
      (by rw [← (square.edgeFst s 1).src_eq, h₃, (square.edgeFst τ 1).src_eq])
  -- The two composites of `s` have the same effect on the entries.
  have hcomm (d : ℕ) : edgeAct ((proj C).app _ p'.edge)
        (edgeAct ((proj C).app _ (square.edgeFst τ 1).edge) d) =
      edgeAct ((proj C).app _ p.edge) (edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) d) := by
    obtain ⟨k, ⟨t⟩, ⟨t'⟩⟩ := square.exists_compStruct_diagonal s
    have e₁ := edgeAct_edgeAct (t.map (proj C)) d
    have e₂ := edgeAct_edgeAct (t'.map (proj C)) d
    rw [← h₂, ← h₃]
    exact e₂.trans e₁.symm
  refine hs'.of_isEquivalence h₃.symm h₂.symm (u := square.edgeFst τ 0) (u' := square.edgeSnd τ 0)
    (p := p) (p' := p') rfl rfl rfl rfl fun e T T' ↦ ?_
  have he : (e.map (proj C)).IsEquivalence := (T.map (proj C)).isEquivalence₀₁
    ((Edge.isEquivalence_mk'_edge_iff (p.map (proj C))).1 h₄.1)
    ((Edge.isEquivalence_mk'_edge_iff ((square.edgeFst τ 0).map (proj C))).1 h₀)
  refine (Edge.isEquivalence_mk'_edge_iff e).1 (isEquivalence_of_component
    ((Edge.isEquivalence_mk'_edge_iff (e.map (proj C))).2 he) fun b hb ↦ ?_)
  have hid : edgeAct ((proj C).app _ e.edge)
      (edgeAct ((proj C).app _ (Edge.id (square.vertex s 0 0)).edge) b) =
      edgeAct ((proj C).app _ e.edge) b :=
    edgeAct_edgeAct ((Edge.CompStruct.compId e).map (proj C)) b
  -- The entry `b` comes from an entry `d` of the lower right corner.
  obtain ⟨c, hc⟩ := exists_edgeAct_eq
    ((Edge.isEquivalence_mk'_edge_iff (p.map (proj C))).1 h₄.1) b
  have hc' : edgeAct ((proj C).app _ p.edge)
      (edgeAct ((proj C).app _ (Edge.id (square.vertex τ 1 0)).edge) c) =
      edgeAct ((proj C).app _ (Edge.id (square.vertex s 0 0)).edge) b := by
    refine (edgeAct_edgeAct ((Edge.CompStruct.compId p).map (proj C)) c).trans (hc.trans ?_)
    refine congrArg (edgeAct · b) ?_
    rw [Edge.id_edge, Edge.id_edge, σ_naturality_apply]
  have hv : IsValid ((proj C).app _ (square.vertex τ 1 0))
      (edgeAct ((proj C).app _ (Edge.id (square.vertex τ 1 0)).edge) c) :=
    isValid_iff.2 (edgeAct_id_edgeAct ((Edge.id (square.vertex τ 1 0)).map (proj C)) c)
  have hv₀ : edgeAct ((proj C).app _ (Edge.id (square.vertex τ 1 0)).edge) c ≠ 0 :=
    fun h ↦ hb (by rw [← hid, ← hc', h, edgeAct_zero, edgeAct_zero])
  by_cases H : ∃ d, edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) d =
      edgeAct ((proj C).app _ (Edge.id (square.vertex τ 1 0)).edge) c
  · obtain ⟨d, hd⟩ := H
    refine isEquivalence_component_left T'
      (a := edgeAct ((proj C).app _ (square.edgeFst τ 1).edge) d) hb ?_ (h₅ hc₁ _) (hc₀ _)
    rw [hcomm, hd, hc']
  · -- The entry is not hit, and we compare the upper horizontal edges.
    refine isEquivalence_component_left T hb hc' (fun h ↦ h₆ _ h fun d hd ↦ H ⟨d, hd.trans hv⟩)
      ((hs _ hv hv₀).resolve_left H)

/-- A criterion for pullback squares of tuples in which every entry of the upper right corner comes
from the lower right one. -/
theorem isPullbackSquare_of_component (hE : IsGeometricSetup C E) {τ : Δ[1] ⊗ Δ[1] ⟶ tuple C}
    (h₁ : (square.edgeFst τ 1).edge ∈ edges E)
    (h₀ : (Edge.mk' ((proj C).app _ (square.edgeFst τ 0).edge)).IsEquivalence)
    (hg : ∀ w w', IsValid ((proj C).app _ (square.vertex τ 1 1)) w →
      IsValid ((proj C).app _ (square.vertex τ 1 1)) w' →
      edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) w =
        edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) w' →
      edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) w ≠ 0 → w = w')
    (hs : ∀ a, IsValid ((proj C).app _ (square.vertex τ 1 0)) a → a ≠ 0 →
      ∃ w, edgeAct ((proj C).app _ (square.edgeSnd τ 1).edge) w = a)
    (hc₁ : ∀ a h, (Edge.mk' (component (square.edgeSnd τ 1).edge a h)).IsEquivalence)
    (hc₀ : ∀ a h, (Edge.mk' (component (square.edgeSnd τ 0).edge a h)).IsEquivalence) :
    IsPullbackSquare τ :=
  isPullbackSquare_of_component_or hE h₁ h₀ hg (fun a ha ha₀ ↦ .inl (hs a ha ha₀)) hc₁ hc₀

end tuple

end SSet
