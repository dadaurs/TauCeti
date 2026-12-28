/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.RelativeGluing
import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.RelativeLift

/-!
# Strict relative gluing on subcomplexes

For an inclusion of simplicial sets, a comparison in the core relative to the boundary
can be made strict by lifting the comparison path. This makes it possible to glue a
diagram with a prescribed value on a subcomplex and a prescribed restriction in the
parameter simultaneously.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 1.9, Proposition 2.14 and the proof of Theorem 5.1.
-/

public section

open CategoryTheory Simplicial MonoidalClosed

universe u

namespace SSet.diagramCore

variable {A B L K Q U : SSet.{u}}

lemma vertex_comp_pre (f : L ⟶ K) (b : K ⟶ Q) :
    vertex b ≫ core.map ((pre f).app Q) = vertex (f ≫ b) := by
  rw [← cancel_mono ((ihom L).obj Q).core.ι, Category.assoc, core.map_ι, ← Category.assoc,
    vertex_ι, vertex_ι, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm]

lemma vertex_comp_ihom_map (b : K ⟶ Q) (q : Q ⟶ U) :
    vertex b ≫ core.map ((ihom K).map q) = vertex (b ≫ q) := by
  rw [← cancel_mono ((ihom K).obj U).core.ι, Category.assoc, core.map_ι, ← Category.assoc,
    vertex_ι, vertex_ι, yonedaEquiv_symm_comp]
  apply yonedaEquiv.symm.injective.eq_iff.mpr
  rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]

lemma vertex_injective : Function.Injective (vertex (K := K) (Q := Q)) := by
  intro f g h
  apply (ihomObj₀Equiv K Q).symm.injective
  apply yonedaEquiv.symm.injective
  rw [← vertex_ι, ← vertex_ι, h]

lemma vertex_surjective : Function.Surjective (vertex (K := K) (Q := Q)) := by
  intro a
  obtain ⟨⟨x, hx⟩, rfl⟩ := yonedaEquiv.symm.surjective a
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv K Q).symm.surjective x
  refine ⟨f, ?_⟩
  rw [← cancel_mono ((ihom K).obj Q).core.ι, vertex_ι, yonedaEquiv_symm_comp]
  rfl

variable [Q.Quasicategory]

/-- Two compatible paths of restrictions can be lifted simultaneously. If their final
endpoints extend to a single diagram, then so do their initial endpoints. -/
theorem exists_comp_eq_of_core_paths (j : A ⟶ B) [Mono j] (f : L ⟶ K) [Mono f]
    (v : L ⟶ (ihom B).obj Q) (a : K ⟶ (ihom A).obj Q) (b : K ⟶ (ihom B).obj Q)
    (H : Δ[1] ⟶ ((ihom L).obj ((ihom B).obj Q)).core)
    (G : Δ[1] ⟶ ((ihom K).obj ((ihom A).obj Q)).core)
    (h₀ : stdSimplex.δ 1 ≫ H = vertex v) (h₁ : stdSimplex.δ 0 ≫ H = vertex (f ≫ b))
    (g₀ : stdSimplex.δ 1 ≫ G = vertex a) (g₁ : stdSimplex.δ 0 ≫ G = vertex (b ≫ (pre j).app Q))
    (he : H ≫ core.map ((ihom L).map ((pre j).app Q)) =
      G ≫ core.map ((pre f).app ((ihom A).obj Q))) :
    ∃ u : K ⟶ (ihom B).obj Q, f ≫ u = v ∧ u ≫ (pre j).app Q = a := by
  have : IsWeakHomotopyEquivalence (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) :=
    .of_postcomp _ (stdSimplex.isTerminalObj₀.from Δ[1])
  obtain ⟨t, -, ht, hw⟩ := exists_lift_pre (stdSimplex.δ 0) j f (vertex b)
    G H (by rw [vertex_comp_pre, h₁]) (by rw [vertex_comp_ihom_map, g₁]) he
  obtain ⟨u, hu⟩ := vertex_surjective (stdSimplex.δ 1 ≫ t)
  refine ⟨u, vertex_injective ?_, vertex_injective ?_⟩
  · rw [← vertex_comp_pre, hu, Category.assoc, ht, h₀]
  · rw [← vertex_comp_ihom_map, hu, Category.assoc, hw, g₀]

/-- A comparison of the restriction of a diagram to a prescribed one, constant over
the parameter subcomplex, lifts to a strict extension with the same parameter values. -/
theorem exists_comp_eq_of_core_path (j : A ⟶ B) [Mono j] (f : L ⟶ K) [Mono f]
    (v : L ⟶ (ihom B).obj Q) (a : K ⟶ (ihom A).obj Q) (b : K ⟶ (ihom B).obj Q)
    (hb : b ≫ (pre j).app Q = a) (H : Δ[1] ⟶ ((ihom L).obj ((ihom B).obj Q)).core)
    (h₀ : stdSimplex.δ 1 ≫ H = vertex v) (h₁ : stdSimplex.δ 0 ≫ H = vertex (f ≫ b))
    (he : H ≫ core.map ((ihom L).map ((pre j).app Q)) =
      stdSimplex.isTerminalObj₀.from _ ≫ vertex (f ≫ a)) :
    ∃ u : K ⟶ (ihom B).obj Q, f ≫ u = v ∧ u ≫ (pre j).app Q = a := by
  have hp : ∀ i : Fin 2, stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 Δ[0] :=
    fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _
  exact exists_comp_eq_of_core_paths j f v a b H (stdSimplex.isTerminalObj₀.from _ ≫ vertex a)
    h₀ h₁ (by rw [← Category.assoc, hp, Category.id_comp])
    (by rw [← Category.assoc, hp, Category.id_comp, hb])
    (by rw [he, Category.assoc, vertex_comp_pre])

/-- Glue a weakly contractible family of diagrams, strictly realizing the diagram
specified by a section over a subcomplex. Both restrictions are simultaneous. -/
theorem exists_gluing_pre_comp_eq (j : A ⟶ B) [Mono j] (f : L ⟶ K) [Mono f]
    {N : K.Elements ⥤ SSet.{u}} (hN : ∀ x, IsWeaklyContractible (N.obj x))
    (Φ : N ⟶ Functor.Elements.π K ⋙ diagramCore ((ihom B).obj Q)) (a : K ⟶ (ihom A).obj Q)
    (ha : ∀ x, Φ.app x ≫ (mapTarget ((pre j).app Q)).app x.obj =
      stdSimplex.isTerminalObj₀.from _ ≫ ((sectionsEquiv K ((ihom A).obj Q)).symm a).app x)
    (s : (Functor.const L.Elements).obj Δ[0] ⟶ f.mapElements ⋙ N) :
    ∃ u : K ⟶ (ihom B).obj Q,
      f ≫ u = sectionsEquiv L ((ihom B).obj Q) (s ≫ Functor.whiskerLeft f.mapElements Φ) ∧
      u ≫ (pre j).app Q = a := by
  obtain ⟨b, hb, h⟩ := exists_gluing_pre j hN Φ a ha
  obtain ⟨H, h₀, h₁, he⟩ := h f s
  exact exists_comp_eq_of_core_path j f _ a b hb H h₀ h₁ he

end SSet.diagramCore
