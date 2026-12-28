/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Morphism
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex

/-!
# Functors which preserve the pullbacks along an edge

A functor `F : X ⟶ Y` of quasicategories *preserves the pullbacks along* an edge `f` of `X`
(`SSet.PreservesPullbacksAlong F f`) if it sends every pullback square whose edge from `(0, 1)` to
`(1, 1)` is `f` to a pullback square. We show that the edges with this property contain the
equivalences and are closed under base change and, inside a geometric setup, under composition. It
is enough to preserve one pullback square for each cospan
(`SSet.PreservesPullbacksAlong.of_exists`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 2.1.1.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace SSet

variable {X Y : SSet.{u}}

/-- A map `F : X ⟶ Y` preserves the pullbacks along the edge `f` of `X` if it sends the pullback
squares whose edge from `(0, 1)` to `(1, 1)` is `f` to pullback squares. -/
@[expose] def PreservesPullbacksAlong (F : X ⟶ Y) (f : X _⦋1⦌) : Prop :=
  ∀ ⦃s : Δ[1] ⊗ Δ[1] ⟶ X⦄, IsPullbackSquare s → (square.edgeFst s 1).edge = f →
    IsPullbackSquare (s ≫ F)

/-- A morphism of geometric setups is a map which preserves the classes of edges and the pullbacks
along the edges in the first class. -/
lemma isGeometricSetupHom_iff {E : Set (X _⦋1⦌)} {E' : Set (Y _⦋1⦌)} {F : X ⟶ Y} :
    IsGeometricSetupHom E E' F ↔
      Set.MapsTo (F.app (op ⦋1⦌)) E E' ∧ ∀ f ∈ E, PreservesPullbacksAlong F f :=
  ⟨fun h ↦ ⟨h.mapsTo, fun _ hf _ hs hsf ↦ h.isPullbackSquare hs (hsf ▸ hf)⟩,
    fun h ↦ ⟨h.1, fun hs he ↦ h.2 _ he hs rfl⟩⟩

variable [Quasicategory Y]

/-- If a functor sends one pullback square to a pullback square, it does so for every pullback
square over the same cospan. -/
lemma IsPullbackSquare.comp_of_comp {σ τ : Δ[1] ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ)
    (hτ : IsPullbackSquare τ) (h₁ : (square.edgeFst τ 1).edge = (square.edgeFst σ 1).edge)
    (h₂ : (square.edgeSnd τ 1).edge = (square.edgeSnd σ 1).edge) {F : X ⟶ Y}
    (h : IsPullbackSquare (σ ≫ F)) : IsPullbackSquare (τ ≫ F) := by
  have hq := (square.cospan_def τ).symm.trans (square.cospan_eq_of_edge_eq h₁ h₂)
  let d : (slice (square.cospan σ)) _⦋0⦌ := slice.objEquiv.symm ⟨square.coneIso.hom ≫ τ, hq⟩
  have hd : slice.IsLimit _ d :=
    (isPullbackSquare_iff_isLimit (square.cospan_eq_of_edge_eq h₁ h₂)).1 hτ
  have hσ' := (isPullbackSquare_iff σ).1 hσ
  obtain ⟨η⟩ := slice.IsLimit.nonempty_edge hσ' d
  let G := slice.map (𝟙 _) F (Category.id_comp (square.cospan σ ≫ F))
  have hη := (hd.isEquivalence hσ' η).map G
  have h' := (isPullbackSquare_comp_iff_isLimit σ F).1 h
  have key : slice.IsLimit _ (G.app _ d) := (slice.isLimit_iff _).2
    ((isTerminalVertex_iff_of_isEquivalence (η.map G) hη).2 ((slice.isLimit_iff _).1 h'))
  have e : square.cospan (τ ≫ F) = square.cospan σ ≫ F := by
    rw [square.cospan_def, ← hq, Category.assoc, Category.assoc]
  refine (isPullbackSquare_iff_isLimit e).2 ((slice.isLimit_iff_of_val_eq ?_).1 key)
  rw [slice.objEquiv_map_app_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp

namespace PreservesPullbacksAlong

variable {F : X ⟶ Y}

/-- It is enough to preserve one pullback square for each cospan. -/
lemma of_exists {f : X _⦋1⦌} (h : ∀ g : X _⦋1⦌, X.δ 0 g = X.δ 0 f →
    ∃ s : Δ[1] ⊗ Δ[1] ⟶ X, (square.edgeSnd s 1).edge = g ∧ (square.edgeFst s 1).edge = f ∧
      IsPullbackSquare s ∧ IsPullbackSquare (s ≫ F)) : PreservesPullbacksAlong F f := by
  rintro s hs rfl
  obtain ⟨t, h₂, h₁, ht, ht'⟩ := h (square.edgeSnd s 1).edge
    (by rw [(square.edgeSnd s 1).tgt_eq, (square.edgeFst s 1).tgt_eq])
  exact ht.comp_of_comp hs h₁.symm h₂.symm ht'

variable [Quasicategory X]

/-- Pullbacks along equivalences are preserved by every functor. -/
lemma of_isEquivalence {x y : X _⦋0⦌} {f : X.Edge x y} (hf : f.IsEquivalence) :
    PreservesPullbacksAlong F f.edge := by
  intro s hs hsf
  have h₁ : (square.edgeFst s 1).IsEquivalence := (Edge.isEquivalence_iff_of_edge_eq hsf).2 hf
  have h₀ := (square.isPullbackSquare_iff_isEquivalence_edgeFst h₁).1 hs
  have key (b : Fin 2) (h : (square.edgeFst s b).IsEquivalence) :
      (square.edgeFst (s ≫ F) b).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq (e' := (square.edgeFst s b).map F)
      (by rw [Edge.map_edge, square.edgeFst_edge, square.edgeFst_edge, ← Category.assoc,
        yonedaEquiv_comp])).2 (h.map F)
  exact (square.isPullbackSquare_iff_isEquivalence_edgeFst (key 1 h₁)).2 (key 0 h₀)

/-- If a functor preserves the pullbacks along `f` and `g`, and these edges lie in a geometric
setup, then it preserves the pullbacks along their composites. -/
lemma of_compStruct {E : Set (X _⦋1⦌)} (hE : IsGeometricSetup X E) {x y z : X _⦋0⦌} {f : X.Edge x y}
    {g : X.Edge y z} {h : X.Edge x z} (t : Edge.CompStruct f g h) (hfE : f.edge ∈ E)
    (hgE : g.edge ∈ E) (hf : PreservesPullbacksAlong F f.edge)
    (hg : PreservesPullbacksAlong F g.edge) : PreservesPullbacksAlong F h.edge := by
  refine of_exists fun k hk ↦ ?_
  obtain ⟨σ, hσ₁, hσ₂, hσ⟩ := hE.exists_isPullbackSquare_of_mem
    (Edge.mk k rfl (hk.trans h.tgt_eq)) g hgE
  obtain ⟨τ, hτ₁, hτ₂, hτ⟩ := hE.exists_isPullbackSquare_of_mem
    ((square.edgeSnd σ 0).ofEq rfl (by rw [← (square.edgeFst σ 1).src_eq, hσ₂, g.src_eq])) f hfE
  obtain ⟨p, h₂, h₀, hs⟩ := rectangle.exists_of_squares_of_compStruct 1 τ σ hτ₁ hτ₂ hσ₂ t
  refine ⟨rectangle.face 1 ≫ p, ?_, ?_,
    (rectangle.isPullbackSquare_paste_horiz_iff p (by rwa [h₀])).1 (by rwa [h₂]), ?_⟩
  · rw [rectangle.edgeSnd_face_one_one_edge, h₀]
    exact hσ₁
  · rw [rectangle.edgeFst_face_edge, hs]
    exact t.d₁
  · rw [Category.assoc]
    refine (rectangle.isPullbackSquare_paste_horiz_iff (p ≫ F) ?_).1 ?_
    · rw [← Category.assoc, h₀]
      exact hg hσ hσ₂
    · rw [← Category.assoc, h₂]
      exact hf hτ hτ₂

/-- If a functor preserves the pullbacks along an edge, then it preserves the pullbacks along its
base changes. -/
lemma of_isPullbackSquare {σ : Δ[1] ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ)
    (h : PreservesPullbacksAlong F (square.edgeFst σ 1).edge) :
    PreservesPullbacksAlong F (square.edgeFst σ 0).edge := by
  intro s hs hsσ
  -- Paste the two squares along the edge `σ(0, 0) ⟶ σ(1, 0)`, after exchanging the coordinates.
  obtain ⟨p, h₂, h₀⟩ : ∃ p : Δ[2] ⊗ Δ[1] ⟶ X,
      rectangle.face 2 ≫ p = (β_ _ _).hom ≫ s ∧ rectangle.face 0 ≫ p = (β_ _ _).hom ≫ σ :=
    rectangle.exists_of_squares _ _ ((square.δ_rev_tensorHom_id_comp_eq_iff _ _ 1 0).2
      (by rw [square.edgeSnd_flip_edge, square.edgeSnd_flip_edge, hsσ]))
  have h₁ : IsPullbackSquare (rectangle.face 1 ≫ p) :=
    (rectangle.isPullbackSquare_paste_horiz_iff p
      (by rw [h₀]; exact (square.isPullbackSquare_flip_iff _).2 hσ)).1
      (by rw [h₂]; exact (square.isPullbackSquare_flip_iff _).2 hs)
  have h₁' : IsPullbackSquare ((β_ _ _).hom ≫ rectangle.face 1 ≫ p ≫ F) := by
    refine h (s := (β_ _ _).hom ≫ rectangle.face 1 ≫ p)
      ((square.isPullbackSquare_flip_iff _).2 h₁) ?_
    rw [square.edgeFst_flip_edge, rectangle.edgeSnd_face_one_one_edge, h₀,
      square.edgeSnd_flip_edge]
  have key := (rectangle.isPullbackSquare_paste_horiz_iff (p ≫ F) (by
    rw [← Category.assoc, h₀]
    exact (square.isPullbackSquare_flip_iff (σ ≫ F)).2 (h hσ rfl))).2
    ((square.isPullbackSquare_flip_iff _).1 h₁')
  rw [← Category.assoc, h₂] at key
  exact (square.isPullbackSquare_flip_iff (s ≫ F)).1 key

end PreservesPullbacksAlong

end SSet
