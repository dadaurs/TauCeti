/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Square

/-!
# Pushforward of Cartesian edges along squares

Let `p : X ⟶ S` be a map of simplicial sets and `b : Δ[1] ⊗ Δ[1] ⟶ S` a square. We say that
pushforward along `b` preserves Cartesian edges if, for every square in `X` over `b` whose two edges
in the first direction are `p`-coCartesian, the edge in the second direction at the end `1` is
`p`-Cartesian as soon as the one at the end `0` is (`SSet.PushforwardPreservesCartesian`).

If the edges of `b` in the first direction act on the fibres of `p` by functors `f` and `f'`, and
those in the second direction by functors `g` and `g'` in the opposite direction, this is the
base change property that the canonical transformation `f' ∘ g ⟶ g' ∘ f` is an equivalence.

It follows that in a square over `b` whose edges in the second direction are Cartesian, the edge in
the first direction at `0` is coCartesian as soon as the one at `1` is
(`SSet.PushforwardPreservesCartesian.isCoCartesian_edgeFst_zero`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

/-- For every square in `X` over `b` whose edges in the first direction are coCartesian, if the
edge in the second direction at `0` is Cartesian, then so is the one at `1`. -/
def PushforwardPreservesCartesian {X S : SSet.{u}} (p : X ⟶ S) (b : Δ[1] ⊗ Δ[1] ⟶ S) : Prop :=
  ∀ σ : Δ[1] ⊗ Δ[1] ⟶ X, σ ≫ p = b →
    (∀ i : Fin 2, (square.edgeFst σ i).IsCoCartesian p) →
      (square.edgeSnd σ 0).IsCartesian p → (square.edgeSnd σ 1).IsCartesian p

/-- The two triangles of a square, with their common long edge. -/
lemma square.exists_compStruct {X : SSet.{u}} (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    ∃ (d : X.Edge (square.vertex σ 0 0) (square.vertex σ 1 1))
      (s : Edge.CompStruct (square.edgeFst σ 0) (square.edgeSnd σ 1) d)
      (s' : Edge.CompStruct (square.edgeSnd σ 0) (square.edgeFst σ 1) d),
      s.simplex = yonedaEquiv (prodStdSimplex₁.ι 1 ≫ σ) ∧
        s'.simplex = yonedaEquiv (prodStdSimplex₁.ι 0 ≫ σ) := by
  let e := X.δ 1 (yonedaEquiv (prodStdSimplex₁.ι 1 ≫ σ))
  have he : X.δ 1 (yonedaEquiv (prodStdSimplex₁.ι 0 ≫ σ)) = e := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, prodStdSimplex₁.δ_one_ι_zero_assoc,
      stdSimplex.yonedaEquiv_δ_comp]
  have h₁ : X.δ 1 e = square.vertex σ 0 0 := by
    rw [← (square.edgeFst σ 0).src_eq, square.edgeFst_zero_edge_eq_δ]
    exact δ_comp_δ_self_apply (i := 1) _
  have h₀ : X.δ 0 e = square.vertex σ 1 1 := by
    rw [← (square.edgeSnd σ 1).tgt_eq, square.edgeSnd_one_edge_eq_δ]
    exact (δ_comp_δ_self_apply (i := 0) _).symm
  exact ⟨.mk e h₁ h₀, .mk _ (square.edgeFst_zero_edge_eq_δ σ).symm
    (square.edgeSnd_one_edge_eq_δ σ).symm rfl, .mk _ (square.edgeSnd_zero_edge_eq_δ σ).symm
    (square.edgeFst_one_edge_eq_δ σ).symm he, rfl, rfl⟩

namespace PushforwardPreservesCartesian

variable {X S : SSet.{u}} {p : X ⟶ S} {b : Δ[1] ⊗ Δ[1] ⟶ S}

/-- In a square over `b` whose edges in the second direction are Cartesian and whose edge in the
first direction at `1` is coCartesian, the edge in the first direction at `0` is coCartesian,
provided that the image of this edge has a coCartesian lift with the same source. -/
theorem isCoCartesian_edgeFst_zero [Quasicategory S] [InnerFibration p]
    (hb : PushforwardPreservesCartesian p b) {σ : Δ[1] ⊗ Δ[1] ⟶ X} (hσ : σ ≫ p = b)
    (hl : ∃ (z : X _⦋0⦌) (g : X.Edge (square.vertex σ 0 0) z), g.IsCoCartesian p ∧
      p.app _ g.edge = p.app _ (square.edgeFst σ 0).edge)
    (h : ∀ i : Fin 2, (square.edgeSnd σ i).IsCartesian p)
    (h₁ : (square.edgeFst σ 1).IsCoCartesian p) : (square.edgeFst σ 0).IsCoCartesian p := by
  obtain ⟨z, g, hg, hge⟩ := hl
  -- The two triangles of the square, with the common long edge `d`.
  obtain ⟨d, s, s', hs, hs'⟩ := square.exists_compStruct σ
  -- A square over `b` with the coCartesian edge `g` in place of the edge of `σ`.
  have hs₂ : S.δ 2 (p.app _ s.simplex) = p.app _ g.edge := by
    rw [← δ_naturality_apply, s.d₂, hge]
  obtain ⟨v, c, hc⟩ := Edge.exists_compStruct_of_exists_lift_horn_zero p (p.app _ s.simplex) g d
    hs₂ (by rw [← δ_naturality_apply, s.d₁])
    fun σ₀ hσ₀ hτ ↦ hg.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  obtain ⟨σ', h₁', h₀', e₁, e₂, e₃, e₄⟩ := c.exists_square s'
  have hσ' : σ' ≫ p = b := by
    rw [← hσ]
    refine prodStdSimplex₁.square_hom_ext (yonedaEquiv.injective ?_) (yonedaEquiv.injective ?_)
    · rw [← Category.assoc, ← Category.assoc, yonedaEquiv_comp (_ ≫ σ'), h₀', hs',
        yonedaEquiv_comp (_ ≫ σ)]
    · rw [← Category.assoc, ← Category.assoc, yonedaEquiv_comp (_ ≫ σ'), h₁', hc, hs,
        yonedaEquiv_comp (_ ≫ σ)]
  have hv : v.IsCartesian p := by
    refine (hb σ' hσ' (Fin.forall_fin_two.2 ⟨hg.of_edge_eq e₁.symm, h₁.of_edge_eq e₄.symm⟩)
      ((h 0).of_edge_eq e₃.symm)).of_edge_eq e₂
  -- Compare `g` with the edge of `σ`.
  obtain ⟨u, c', hc'⟩ := hg.exists_compStruct (square.edgeFst σ 0) hge.symm
  obtain ⟨t, -⟩ := Edge.exists_compStruct_of_exists_lift_horn_three_zero p
    (S.σ 1 (p.app _ s.simplex)) c' s c (δ_comp_σ_self_apply (1 : Fin 3) _)
    ((δ_comp_σ_succ_apply (1 : Fin 3) _).trans hc.symm)
    ((δ_comp_σ_of_gt'_apply (i := (3 : Fin 4)) (j := (1 : Fin 3)) (by decide) _).trans
      ((congrArg (S.σ 1) hs₂).trans hc'.symm))
    fun σ₀ hσ₀ hτ ↦ hg.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  have hu : p.app _ u.edge = S.σ 0 (p.app _ z) := by
    rw [← c'.d₀, δ_naturality_apply, hc']
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    rw [← δ_naturality_apply, g.tgt_eq]
  have hu' : u.IsEquivalence := by
    refine Edge.IsCartesian.isEquivalence_of_app_edge_eq (p := p) ?_ hu
    refine (h 1).left_of_compStruct_of_exists_lift hv t
      ⟨_, .id _, (Edge.isEquivalence_id _).isCartesian p, ?_⟩
    have hz : p.app _ (square.vertex σ 1 0) = p.app _ z := by
      rw [← u.tgt_eq, δ_naturality_apply, hu]
      exact δ_comp_σ_self_apply (n := 0) 0 _
    rw [Edge.id_edge, σ_naturality_apply, hz, hu]
  exact hg.of_compStruct (hu'.isCoCartesian p) c'

end PushforwardPreservesCartesian

end SSet
