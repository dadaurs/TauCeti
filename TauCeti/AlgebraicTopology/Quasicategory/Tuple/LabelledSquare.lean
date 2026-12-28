/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.GeometricSetup
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Labelled
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.PullbackCriterion

/-!
# Pullback squares of tuples with entries in a diagram

Consider a square of tuples all of whose entries are objects of a diagram `g : N(P) ⟶ C`, whose
vertical maps lie over identities of finite pointed sets and in the class `E`, and whose horizontal
maps have identities as components. It is a pullback square if the horizontal maps do not repeat
entries, and the entries of the upper right corner which are omitted by them are not changed by the
vertical map (`SSet.tuple.isPullbackSquare_labelled`).
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory TauCeti

namespace SSet.tuple

open finPointedOp

variable {C : SSet.{u}} {P : Type u} [Preorder P]

/-- **A criterion for pullback squares in a diagram.** The first direction of the square is the
vertical one, in which the finite pointed sets are constant and the maps lie in `E`. In the second
direction the labels are preserved. -/
theorem isPullbackSquare_labelled [Quasicategory C] {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E)
    (g : nerve P ⟶ C) (hg : ∀ {x y : P} (hxy : x ≤ y), g.app _ (nerve.leEdge hxy).edge ∈ E)
    {β : Δ[1] ⟶ finPointedOp.{u}} {w : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ → ℕ → P}
    (h : IsLabelling (snd _ _ ≫ β) w)
    (hw : ∀ i a, IsValid (finPointedOp.δ 0 (yonedaEquiv β)) a → edgeAct (yonedaEquiv β) a ≠ 0 →
      w (square.vertex (𝟙 _) i 0) (edgeAct (yonedaEquiv β) a) = w (square.vertex (𝟙 _) i 1) a)
    (hβ : ∀ a a', IsValid (finPointedOp.δ 0 (yonedaEquiv β)) a →
      IsValid (finPointedOp.δ 0 (yonedaEquiv β)) a' →
      edgeAct (yonedaEquiv β) a = edgeAct (yonedaEquiv β) a' → edgeAct (yonedaEquiv β) a ≠ 0 →
      a = a')
    (hs : ∀ a, IsValid (finPointedOp.δ 1 (yonedaEquiv β)) a → a ≠ 0 →
      (∃ a', edgeAct (yonedaEquiv β) a' = a) ∨
        w (square.vertex (𝟙 _) 0 0) a = w (square.vertex (𝟙 _) 1 0) a) :
    IsPullbackSquare (labelled g h) := by
  let e₁ (j : Fin 2) := (square.edgeFst (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) j)
  let e₂ (i : Fin 2) := (square.edgeSnd (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) i)
  have he₁ (j : Fin 2) : (square.edgeFst (labelled g h) j).edge =
      (labelled g h).app _ (e₁ j).edge := by
    rw [← square.edgeFst_comp_edge, Category.id_comp]
  have he₂ (i : Fin 2) : (square.edgeSnd (labelled g h) i).edge =
      (labelled g h).app _ (e₂ i).edge := by
    rw [← square.edgeSnd_comp_edge, Category.id_comp]
  have hb₁ (j : Fin 2) : (Edge.mk' ((snd _ _ ≫ β).app _ (e₁ j).edge)).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq (e := square.edgeFst (snd Δ[1] Δ[1] ≫ β) j) ?_).1
      (square.isEquivalence_edgeFst_snd_comp β j)
    rw [Edge.mk'_edge, ← square.edgeFst_comp_edge, Category.id_comp]
  have hb₂ (i : Fin 2) : (snd _ _ ≫ β).app _ (e₂ i).edge = yonedaEquiv β := by
    rw [← square.edgeSnd_comp_edge, Category.id_comp, square.edgeSnd_edge, lift_snd_assoc,
      Category.id_comp]
  have hv₀ (i : Fin 2) : (proj C).app _ (square.vertex (labelled g h) i 1) =
      finPointedOp.δ 0 (yonedaEquiv β) := by
    rw [← (square.edgeSnd (labelled g h) i).tgt_eq, he₂, δ_naturality_apply,
      proj_app_labelled_app, hb₂]
  have hv₁ (i : Fin 2) : (proj C).app _ (square.vertex (labelled g h) i 0) =
      finPointedOp.δ 1 (yonedaEquiv β) := by
    rw [← (square.edgeSnd (labelled g h) i).src_eq, he₂, δ_naturality_apply,
      proj_app_labelled_app, hb₂]
  have hc (i : Fin 2) (a : ℕ) (h') :
      (Edge.mk' (component (square.edgeSnd (labelled g h) i).edge a h')).IsEquivalence := by
    revert h'
    rw [he₂]
    refine fun h' ↦ isEquivalence_component_labelled g h _ (fun a ha h₀ ↦ ?_) h'
    rw [δ_naturality_apply, hb₂] at ha
    rw [hb₂] at h₀ ⊢
    rw [(e₂ i).src_eq, (e₂ i).tgt_eq]
    exact hw i a ha h₀
  have hq : (proj C).app _ (square.edgeSnd (labelled g h) 1).edge = yonedaEquiv β := by
    rw [he₂, proj_app_labelled_app, hb₂]
  refine isPullbackSquare_of_component_or hE ?_ ?_ ?_ ?_ (hc 1) (hc 0)
  · rw [he₁]
    exact labelled_app_mem_edges g h _ (hb₁ 1) hg
  · rw [he₁, proj_app_labelled_app]
    exact hb₁ 0
  · rw [hv₀, hq]
    exact hβ
  · intro a ha ha₀
    rw [hv₁] at ha
    rw [hq]
    refine (hs a ha ha₀).imp_right fun hl h' ↦ ?_
    revert h'
    rw [he₁]
    intro h'
    have hid : (snd _ _ ≫ β).app _ (e₁ 0).edge = finPointedOp.σ 0 (finPointedOp.δ 1
        (yonedaEquiv β)) := by
      rw [← square.edgeFst_comp_edge, Category.id_comp, square.edgeFst_snd_comp_edge, Edge.id_edge]
      rfl
    have hv : IsValid ((snd _ _ ≫ β).app _ ((Δ[1] ⊗ Δ[1] : SSet.{u}).δ 0 (e₁ 0).edge)) a := by
      rw [δ_naturality_apply, hid]
      exact (δ_comp_σ_self_apply (0 : Fin 1) _).symm ▸ ha
    have hac : edgeAct ((snd _ _ ≫ β).app _ (e₁ 0).edge) a = a := by
      rw [hid]
      exact ha
    have hxy : w ((Δ[1] ⊗ Δ[1] : SSet.{u}).δ 1 (e₁ 0).edge)
        (edgeAct ((snd _ _ ≫ β).app _ (e₁ 0).edge) a) =
        w ((Δ[1] ⊗ Δ[1] : SSet.{u}).δ 0 (e₁ 0).edge) a := by
      rw [hac, (e₁ 0).src_eq, (e₁ 0).tgt_eq]
      exact hl
    rw [component_labelled g h _ hv h' hxy.le rfl rfl]
    exact isEquivalence_app_leEdge g _ hxy

end SSet.tuple
