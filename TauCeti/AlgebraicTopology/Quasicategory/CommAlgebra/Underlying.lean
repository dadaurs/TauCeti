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

/-- The value of the evaluation of functors at a vertex. -/
lemma ev_app_mk (G : (ihomFamily q f) _⦋0⦌) (k : K _⦋0⦌) :
    (ev q f).app _ ((k, G) : (K ⊗ ihomFamily q f : SSet.{u}) _⦋0⦌) = (evalAt q f k).app _ G := by
  have hk : (const k : ihomFamily q f ⟶ K).app _ G = k := by
    refine (show _ = K.map (SimplexCategory.const _ _ 0).op k from rfl).trans ?_
    simp [SimplexCategory.const_eq_id]
  rw [evalAt_eq]
  exact congrArg (fun s ↦ (ev q f).app _ ((s, G) : (K ⊗ ihomFamily q f : SSet.{u}) _⦋0⦌)) hk.symm

variable (q f) in
/-- The edge from the value of a functor at `k` to its value at `k'` given by an edge `k ⟶ k'` of
the shape. -/
noncomputable def mapEdge (G : (ihomFamily q f) _⦋0⦌) {k k' : K _⦋0⦌} (e : Edge k k') :
    Edge ((evalAt q f k).app _ G) ((evalAt q f k').app _ G) :=
  .mk ((e.tensor (Edge.id G)).map (ev q f)).edge 
    (((e.tensor (Edge.id G)).map (ev q f)).src_eq.trans (ev_app_mk G k))
    (((e.tensor (Edge.id G)).map (ev q f)).tgt_eq.trans (ev_app_mk G k'))

lemma mapEdge_edge (G : (ihomFamily q f) _⦋0⦌) {k k' : K _⦋0⦌} (e : Edge k k') :
    (mapEdge q f G e).edge = ((e.tensor (Edge.id G)).map (ev q f)).edge :=
  (rfl)

/-- The edge between two values of a functor lies over the image of the edge of the shape. -/
lemma map_mapEdge_edge (G : (ihomFamily q f) _⦋0⦌) {k k' : K _⦋0⦌}
    (e : Edge k k') : ((mapEdge q f G e).map q).edge =
      f.app _ ((e.edge, (π q f).app _ (Edge.id G).edge) : (K ⊗ Z : SSet.{u}) _⦋1⦌) :=
  congrArg (fun g : K ⊗ ihomFamily q f ⟶ B ↦ g.app (op ⦋1⦌) (e.edge, (Edge.id G).edge))
    (ev_comp q f)

/-- The value of a map of functors at `k` lies over the image of the identity of `k`. -/
lemma map_map_evalAt_edge {G G' : (ihomFamily q f) _⦋0⦌} (φ : Edge G G') (k : K _⦋0⦌) :
    ((φ.map (evalAt q f k)).map q).edge =
      f.app _ (((Edge.id k).edge, (π q f).app _ φ.edge) : (K ⊗ Z : SSet.{u}) _⦋1⦌) :=
  (congrArg (q.app _) (tensor_id_map_ev_edge φ k)).symm.trans
    (congrArg (fun g : K ⊗ ihomFamily q f ⟶ B ↦ g.app (op ⦋1⦌) ((Edge.id k).edge, φ.edge))
      (ev_comp q f))

/-- Maps of functors are natural in edges of the shape. -/
lemma homMk_map_evalAt_comp_mapEdge {G G' : (ihomFamily q f) _⦋0⦌}
    (φ : Edge G G') {k k' : K _⦋0⦌} (e : Edge k k') :
    homMk (φ.map (evalAt q f k)) ≫ homMk (mapEdge q f G' e) =
      homMk (mapEdge q f G e) ≫ homMk (φ.map (evalAt q f k')) := by
  have h₁ := ((Edge.CompStruct.idComp e).tensor (.compId φ)).map (ev q f)
  have h₂ := ((Edge.CompStruct.compId e).tensor (.idComp φ)).map (ev q f)
  let a : Edge ((evalAt q f k).app _ G) ((evalAt q f k').app _ G') :=
    .mk ((e.tensor φ).map (ev q f)).edge
      (((e.tensor φ).map (ev q f)).src_eq.trans (ev_app_mk G k))
      (((e.tensor φ).map (ev q f)).tgt_eq.trans (ev_app_mk G' k'))
  exact (homMk_comp_homMk (e₀₂ := a) (.mk h₁.simplex
    (h₁.d₂.trans (tensor_id_map_ev_edge φ k)) h₁.d₀ h₁.d₁)).trans
      (homMk_comp_homMk (e₀₂ := a) (.mk h₂.simplex
        h₂.d₂ (h₂.d₀.trans (tensor_id_map_ev_edge φ k')) h₂.d₁)).symm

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

variable (q) in
/-- The value of a commutative algebra at a finite pointed set. -/
noncomputable abbrev algebraFunctors.eval (k : (nerve FinPointed.{u}) _⦋0⦌) :
    algebraFunctors q ⟶ X :=
  markedFamily.ι q _ _ ≫ ihomFamily.evalAt q algebraShape k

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
