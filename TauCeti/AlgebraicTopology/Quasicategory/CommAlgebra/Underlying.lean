/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Pairs
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalConservative

/-!
# The underlying object of a commutative algebra

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. We show that a map of commutative
algebras in `q` is an equivalence if it is an equivalence on underlying objects.

## Main results

* `SSet.algebraFunctors.isEquivalence_of_evalAt_one`

## References

* J. Lurie, *Higher Algebra*, Lemma 3.2.2.6.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed

namespace SSet

open HomotopyCategory

namespace ihomFamily

variable {X B K Z : SSet.{u}} {q : X ⟶ B} {f : K ⊗ Z ⟶ B}

/-- The value of a map of functors at a vertex, as the value of the evaluation. -/
lemma tensor_id_map_ev_edge {G G' : (ihomFamily q f) _⦋0⦌} (φ : Edge G G') (k : K _⦋0⦌) :
    (((Edge.id k).tensor φ).map (ev q f)).edge = (φ.map (evalAt q f k)).edge := by
  rw [Edge.map_edge, Edge.map_edge, evalAt_eq]
  exact congrArg (fun s ↦ (ev q f).app _ (s, φ.edge)) (const_app_one k φ.edge).symm

/-- Maps of functors are natural in edges of the shape. -/
lemma homMk_tensor_id_map_ev_comp {G G' : (ihomFamily q f) _⦋0⦌} (φ : Edge G G')
    {k k' : K _⦋0⦌} (e : Edge k k') :
    homMk (((Edge.id k).tensor φ).map (ev q f)) ≫ homMk ((e.tensor (Edge.id G')).map (ev q f)) =
      homMk ((e.tensor (Edge.id G)).map (ev q f)) ≫
        homMk (((Edge.id k').tensor φ).map (ev q f)) :=
  (homMk_comp_homMk (((Edge.CompStruct.idComp e).tensor (.compId φ)).map (ev q f))).trans
    (homMk_comp_homMk (((Edge.CompStruct.compId e).tensor (.idComp φ)).map (ev q f))).symm

end ihomFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

/-- A commutative algebra sends inert maps to coCartesian edges. -/
lemma algebraFunctors.isCoCartesian_map_ev (A : (algebraFunctors q) _⦋0⦌) {m n : FinPointed.{u}}
    {f : m ⟶ n} (hf : f.IsInert) : (((nerve.edgeMk f).tensor (Edge.id
      ((markedFamily.ι q algebraShape algebraInertEdges).app _ A))).map
        (ihomFamily.ev q algebraShape)).IsCoCartesian q :=
  ihomFamily.preservesMarked_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 A.property)
    (nerve.edgeMk f) hf

variable [SymmetricMonoidal q]

/-- A map between functors which send inert maps to coCartesian edges is an equivalence if it is an
equivalence on underlying objects. -/
theorem ihomFamily.PreservesMarked.isEquivalence_of_evalAt_one
    {A B : (ihomFamily q algebraShape) _⦋0⦌} (hA : PreservesMarked algebraInertEdges A)
    (hB : PreservesMarked algebraInertEdges B) (ψ : Edge A B)
    (h : (ψ.map (evalAt q algebraShape (FinPointed.mk 1).vertex)).IsEquivalence) :
    ψ.IsEquivalence := by
  have hq : IsSegal q := SymmetricMonoidal.isSegal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  refine (ihomFamily.isEquivalence_iff ψ).2 ⟨?_, fun k ↦ ?_⟩
  · exact (Edge.isEquivalence_iff_of_edge_eq
        (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)).1
      (Edge.isEquivalence_id (stdSimplex.obj₀Equiv.symm 0))
  · obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective k
    refine (Edge.isEquivalence_iff_of_edge_eq (ihomFamily.tensor_id_map_ev_edge ψ _)).1
      (((isSegal_iff_isSegalAlong q).1 hq n).isEquivalence_of_forall_square_of_map_eq
        (((Edge.id n.vertex).tensor ψ).map (ihomFamily.ev q algebraShape)) ?_ fun i ↦
          ⟨_, _, ((nerve.edgeMk (ρ i)).tensor (Edge.id _)).map (ihomFamily.ev q _),
            ((nerve.edgeMk (ρ i)).tensor (Edge.id _)).map (ihomFamily.ev q _),
            ((Edge.id (FinPointed.mk 1).vertex).tensor ψ).map (ihomFamily.ev q _), ?_, ?_, ?_, ?_,
            ihomFamily.homMk_tensor_id_map_ev_comp ψ (nerve.edgeMk (ρ i))⟩)
    · refine Eq.trans ?_ (Edge.id_edge n.vertex)
      exact congrArg (fun f : _ ⟶ nerve FinPointed.{u} ↦ f.app (op ⦋1⦌)
        ((Edge.id n.vertex).edge, ψ.edge)) (ihomFamily.ev_comp q algebraShape)
    · exact ihomFamily.preservesMarked_iff.1 hA (nerve.edgeMk (ρ i)) (isInert_ρ i)
    · exact ihomFamily.preservesMarked_iff.1 hB (nerve.edgeMk (ρ i)) (isInert_ρ i)
    · exact congrArg (fun f : _ ⟶ nerve FinPointed.{u} ↦ f.app (op ⦋1⦌)
        ((nerve.edgeMk (ρ i)).edge, (Edge.id B).edge))
          (ihomFamily.ev_comp q algebraShape)
    · exact (Edge.isEquivalence_iff_of_edge_eq (ihomFamily.tensor_id_map_ev_edge ψ _)).2 h

/-- **Equivalences of commutative algebras are detected on underlying objects.** -/
theorem algebraFunctors.isEquivalence_of_evalAt_one {A B : (algebraFunctors q) _⦋0⦌} (φ : Edge A B)
    (h : (φ.map (markedFamily.ι q _ _ ≫
      ihomFamily.evalAt q algebraShape (FinPointed.mk 1).vertex)).IsEquivalence) :
    φ.IsEquivalence := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  exact (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ φ).1
    (((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 A.property).isEquivalence_of_evalAt_one
      ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 B.property) _ h)

end SSet
