/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalRestriction

/-!
# Replacing the vertices of a diagram

Let `D : K ⟶ Y` be a diagram in a quasicategory, and let `y k ⟶ D k` be an equivalence for every
vertex `k` of `K`. We show that `D` is equivalent to a diagram with vertices `y k`
(`SSet.exists_equivalentFunctors_of_vertices`). The restriction of diagrams to the discrete
simplicial set of vertices is a categorical fibration, so it lifts equivalences.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 2.4.6.5 and Proposition 3.1.2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {K Y : SSet.{u}}

/-- Maps out of a discrete simplicial set agree when they agree on vertices. -/
lemma hom_ext_of_const {J : Type u} {f f' : (Functor.const SimplexCategoryᵒᵖ).obj J ⟶ Y}
    (h : ∀ j : J, f.app (op ⦋0⦌) j = f'.app (op ⦋0⦌) j) : f = f' := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun j ↦ ?_)
  exact (NatTrans.naturality_apply f (n.unop.const ⦋0⦌ 0).op j).trans
    ((congrArg _ (h j)).trans (NatTrans.naturality_apply f' (n.unop.const ⦋0⦌ 0).op j).symm)

/-- A family of edges as a homotopy of discrete diagrams. -/
private def discreteHomotopy {J : Type u} {x y : J → Y _⦋0⦌} (e : ∀ j, Edge (x j) (y j)) :
    (Functor.const SimplexCategoryᵒᵖ).obj J ⊗ Δ[1] ⟶ Y where
  app n := ↾fun p ↦ (yonedaEquiv.symm (e p.1).edge).app n p.2
  naturality m n g := by
    ext p
    exact NatTrans.naturality_apply (yonedaEquiv.symm (e p.1).edge) g p.2

/-- A diagram in a quasicategory is equivalent to a diagram with prescribed vertices, when these are
equivalent to the given ones. -/
theorem exists_equivalentFunctors_of_vertices [Y.Quasicategory] (D : K ⟶ Y) (y : K _⦋0⦌ → Y _⦋0⦌)
    (e : ∀ k, Edge (y k) (D.app _ k)) (he : ∀ k, (e k).IsEquivalence) :
    ∃ D' : K ⟶ Y, (∀ k, D'.app _ k = y k) ∧ EquivalentFunctors D' D := by
  let j : (Functor.const SimplexCategoryᵒᵖ).obj (K _⦋0⦌) ⟶ K := points id
  have : Mono j := mono_points Function.injective_id
  have hj (k : K _⦋0⦌) : j.app _ k = k := points_app_zero id k
  let H : Homotopy (points y) (j ≫ D) := Homotopy.mk' (discreteHomotopy e)
    (hom_ext_of_const fun k ↦ (e k).yonedaEquiv_symm_edge_app_zero.trans (points_app_zero y k).symm)
    (hom_ext_of_const fun k ↦ (e k).yonedaEquiv_symm_edge_app_one.trans <| by
      rw [NatTrans.comp_app_apply, hj])
  have hH (k) : (H.component k).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (he k)
    refine (H.component_edge k).trans ?_
    conv_rhs => rw [← yonedaEquiv.apply_symm_apply (e k).edge]
    congr 1
  have hD : (ihomObj₀Equiv _ _).symm (j ≫ D) =
      ((pre j).app Y).app _ ((ihomObj₀Equiv _ _).symm D) :=
    (pre_app_app_ihomObj₀Equiv_symm _ _).symm
  let a := ((ihomEdgeEquiv _ _).symm H).ofEq rfl hD
  have ha : a.IsEquivalence := by
    refine (Edge.isEquivalence_ofEq_iff _ _).2
      ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun k ↦ ?_)
    have h := hH k
    rwa [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] at h
  obtain ⟨G, b, hb, hab⟩ := CategoricalFibration.exists_isEquivalence_lift_target
    ((pre j).app Y) _ a ha
  obtain ⟨D', rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective G
  refine ⟨D', fun k ↦ ?_, EquivalentFunctors.iff_exists_edge.2 ⟨b, hb⟩⟩
  have h : j ≫ D' = points y := by
    apply (ihomObj₀Equiv _ _).symm.injective
    rw [← pre_app_app_ihomObj₀Equiv_symm]
    exact ((b.map ((pre j).app Y)).src_eq.symm.trans (congrArg _ hab)).trans a.src_eq
  have h' := congrArg (fun f ↦ f.app (op ⦋0⦌) k) h
  rw [NatTrans.comp_app_apply, hj] at h'
  exact h'.trans (points_app_zero y k)

end SSet
