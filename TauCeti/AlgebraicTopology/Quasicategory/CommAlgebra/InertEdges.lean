/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalBase
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalConservative
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# Functors which preserve inert maps

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. A functor `N(Fin_*) ⟶ C^⊗` over
`N(Fin_*)` is a commutative algebra as soon as it sends the projections `ρ i : ⟨n⟩ ⟶ ⟨1⟩` to
coCartesian edges.

## Main results

* `SSet.ihomFamily.preservesMarked_of_forall_ρ`: the criterion for commutative algebras.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.2.7 and Remark 2.1.2.9.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed

namespace SSet

open HomotopyCategory

variable {X S : SSet.{u}}

variable {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]

/-- A functor on finite pointed sets preserves inert maps if it sends the projections `ρ i` to
coCartesian edges. -/
theorem ihomFamily.preservesMarked_of_forall_ρ {G : (ihomFamily q algebraShape) _⦋0⦌}
    (h : ∀ (n : FinPointed.{u}) (i : Fin n.len),
      (((nerve.edgeMk (ρ i)).tensor (Edge.id G)).map (ev q algebraShape)).IsCoCartesian q) :
    PreservesMarked algebraInertEdges G := by
  have hq : IsSegal q := SymmetricMonoidal.isSegal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  refine ihomFamily.preservesMarked_iff.2 fun k k' e he ↦ ?_
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective k'
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  refine ((isSegal_iff_isSegalAlong q).1 hq n).isCoCartesian_of_forall_comp _ ?_ fun i ↦ ?_
  · exact congrArg (fun g : _ ⟶ nerve FinPointed.{u} ↦ g.app (op ⦋0⦌) (n.vertex, G))
      (ihomFamily.ev_comp q algebraShape)
  · have hf : f.IsInert := he
    obtain ⟨j, hj⟩ := ((inert_iff _).1 (
      inert.comp_mem f (ρ i) ((inert_iff _).2 hf) ((inert_iff _).2 (isInert_ρ i)))).exists_eq_ρ
    refine ⟨_, ((nerve.edgeMk (ρ i)).tensor (Edge.id G)).map (ev q algebraShape),
      ((nerve.edgeMk (ρ j)).tensor (Edge.id G)).map (ev q algebraShape), h n i, ?_, h m j,
      ⟨((((nerve.nonempty_compStruct_iff f (ρ i) (ρ j)).2 hj).some).tensor (.idComp _)).map _⟩⟩
    exact congrArg (fun g : _ ⟶ nerve FinPointed.{u} ↦ g.app (op ⦋1⦌)
      ((nerve.edgeMk (ρ i)).edge, (Edge.id G).edge)) (ihomFamily.ev_comp q algebraShape)

/-- The variant of `ihomFamily.preservesMarked_of_forall_ρ` for sections: a section
of `q` sends inert morphisms to coCartesian edges if it sends the projections `ρ i` to coCartesian
edges. -/
theorem isCoCartesian_map_of_forall_ρ {g : nerve FinPointed.{u} ⟶ X} (hg : g ≫ q = 𝟙 _)
    (h : ∀ (n : FinPointed.{u}) (i : Fin n.len), ((nerve.edgeMk (ρ i)).map g).IsCoCartesian q)
    {x y : (nerve FinPointed.{u}) _⦋0⦌} (e : Edge x y) (he : inert e.edge.hom) :
    (e.map g).IsCoCartesian q := by
  have hq : IsSegal q := SymmetricMonoidal.isSegal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  refine ((isSegal_iff_isSegalAlong q).1 hq n).isCoCartesian_of_forall_comp _ ?_ fun i ↦ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) n.vertex
  · obtain ⟨j, hj⟩ := ((inert_iff _).1 (
      inert.comp_mem f (ρ i) he ((inert_iff _).2 (isInert_ρ i)))).exists_eq_ρ
    exact ⟨_, (nerve.edgeMk (ρ i)).map g, (nerve.edgeMk (ρ j)).map g, h n i,
      ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋1⦌)) _, h m j,
      ⟨((nerve.nonempty_compStruct_iff f (ρ i) (ρ j)).2 hj).some.map g⟩⟩

end SSet
