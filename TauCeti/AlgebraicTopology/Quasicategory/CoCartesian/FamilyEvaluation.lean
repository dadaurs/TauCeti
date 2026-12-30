/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.HomotopyPresheaf
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Comparison of the evaluations of a family of functors at two vertices

Let `q : X ⟶ B` be an inner fibration and `f : K × Z ⟶ B` a family of maps. We consider the functors
`K ⟶ X` over `f(-, z)` which send the edges in a set `M` to coCartesian edges. If `e : k ⟶ k'` is an
edge in `M` such that `f(e, z)` is degenerate, then the evaluations of these functors at `k` and at
`k'` are equivalent.

## Main results

* `SSet.markedFamily.exists_isEquivalence_fiberEval`.

## References

* J. Lurie, *Higher Topos Theory*, §3.2.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.markedFamily

variable {X B K Z : SSet.{u}} {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {M : Set (K _⦋1⦌)} {z : Z _⦋0⦌}

/-- **Comparison of evaluations.** A marked edge `e : k ⟶ k'` of the shape with degenerate image
defines an equivalence between the evaluations at `k` and `k'`. -/
theorem exists_isEquivalence_fiberEval [InnerFibration q] {k k' : K _⦋0⦌} (e : Edge k k')
    (he : e.edge ∈ M) {b : B _⦋0⦌} (h : f.app _ (k, z) = b) (h' : f.app _ (k', z) = b)
    (hb : f.app _ (e.edge, Z.σ 0 z) = B.σ 0 b) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (fiberEval q f M k h))
      ((ihomObj₀Equiv _ _).symm (fiberEval q f M k' h')), α.IsEquivalence := by
  let F : SSet.{u} := fiber (ι q f M ≫ ihomFamily.π q f) z
  let g : F ⊗ Δ[1] ⟶ X :=
    CartesianMonoidalCategory.lift (snd _ _ ≫ yonedaEquiv.symm e.edge) (fst _ _) ≫
      fiberEv q f M z
  have hg : g ≫ q = snd _ _ ≫ yonedaEquiv.symm (Edge.id b).edge := by
    have h₁ : yonedaEquiv.symm e.edge ≫ CartesianMonoidalCategory.lift (𝟙 K) (const z) ≫ f =
        yonedaEquiv.symm (Edge.id b).edge := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.id_edge, ← hb]
      exact congrArg (f.app _) (lift_id_const_app_one z e.edge)
    rw [← h₁, Category.assoc, fiberEv_comp, CartesianMonoidalCategory.lift_fst_assoc,
      Category.assoc]
  let H : Homotopy (fiberEval q f M k h ≫ (fiber q b).ι)
      (fiberEval q f M k' h' ≫ (fiber q b).ι) := by
    refine Homotopy.mk' g ?_ ?_
    · rw [fiberEval_ι, ← Category.assoc, comp_lift, e.ι₀_snd_yonedaEquiv_symm_edge, ι₀_fst]
    · rw [fiberEval_ι, ← Category.assoc, comp_lift, e.ι₁_snd_yonedaEquiv_symm_edge, ι₁_fst]
  obtain ⟨H', hH'⟩ : ∃ H' : Homotopy (fiberEval q f M k h) (fiberEval q f M k' h'),
      H'.h ≫ (fiber q b).ι = g := by
    have hc : g ≫ q = const b := by
      rw [hg, (Equiv.symm_apply_eq _).2 (yonedaEquiv_const_one b).symm, comp_const]
    refine ⟨Homotopy.mk' (fiber.lift g q b hc) ?_ ?_, fiber.lift_ι _ _ _ _⟩
    · rw [← cancel_mono (fiber q b).ι, Category.assoc, fiber.lift_ι, ← H.h₀]
      rfl
    · rw [← cancel_mono (fiber q b).ι, Category.assoc, fiber.lift_ι, ← H.h₁]
      rfl
  refine ⟨(ihomEdgeEquiv _ _).symm H', ?_⟩
  refine Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _ |>.2 fun x ↦ ?_
  rw [Edge.isEquivalence_iff_isCoCartesian _ (stdSimplex.isTerminalObj₀.from _)
    stdSimplex.isTerminalObj₀]
  refine .of_isPullback (fiber.isPullback q b) ((isCoCartesian_fiberEv x e he).of_edge_eq ?_)
  rw [Edge.map_edge, Edge.map_edge _ (fiber q b).ι, ihomEdgeEquiv_symm_map_evalAt_edge,
    ← yonedaEquiv_comp, Category.assoc, hH', ← yonedaEquiv.apply_symm_apply e.edge,
    ← yonedaEquiv_comp, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift, comp_const,
    Category.comp_id, lift_snd_assoc, Category.id_comp, lift_fst]

end SSet.markedFamily
