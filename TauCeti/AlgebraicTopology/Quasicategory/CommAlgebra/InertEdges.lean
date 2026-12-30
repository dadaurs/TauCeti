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
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalConservative
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# Functors which preserve inert maps

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. A functor `N(Fin_*) ⟶ C^⊗` over
`N(Fin_*)` is a commutative algebra as soon as it sends the projections `ρ i : ⟨n⟩ ⟶ ⟨1⟩` to
coCartesian edges.

## Main results

* `SSet.IsSegalAlong.isCoCartesian_of_forall_comp`: an edge is coCartesian if its composites with
  the coCartesian edges over a Segal family are.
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

/-- **CoCartesian edges are detected on Segal components.** Let `p` satisfy the Segal condition
along the edges `e i : s ⟶ r i`. An edge `a : x ⟶ y` with target over `s` is coCartesian if its
composites with coCartesian edges `y ⟶ y' i` over the edges `e i` are coCartesian. -/
theorem IsSegalAlong.isCoCartesian_of_forall_comp {ι : Type*} [S.Quasicategory] {p : X ⟶ S}
    [CoCartesianFibration p] {s : S _⦋0⦌} {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)}
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] (hp : IsSegalAlong p e) {x y : X _⦋0⦌}
    (a : Edge x y) (hy : p.app _ y = s)
    (h : ∀ i, ∃ (y' : X _⦋0⦌) (c : Edge y y') (d : Edge x y'), c.IsCoCartesian p ∧
      (c.map p).edge = (e i).edge ∧ d.IsCoCartesian p ∧ Nonempty (Edge.CompStruct a c d)) :
    a.IsCoCartesian p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨z, a', ha', hae⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) (a.map p)
  obtain ⟨v, c, hc⟩ := ha'.exists_compStruct a hae.symm
  have hv : (v.map p).edge = S.σ 0 s := by
    rw [Edge.map_edge, ← c.d₀, δ_naturality_apply, hc]
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans (congrArg _ ?_)
    refine (congrArg _ hae).trans ?_
    exact (a.map p).tgt_eq.trans hy
  refine ha'.of_compStruct (Edge.IsEquivalence.isCoCartesian ?_ p) c
  refine hp.isEquivalence_of_forall_square_of_map_eq v hv fun i ↦ ?_
  obtain ⟨y', b, d, hb, hbe, hd, ⟨τ⟩⟩ := h i
  obtain ⟨w, ⟨σ⟩⟩ := Edge.exists_compStruct v b
  have hw : homMk a' ≫ homMk w = homMk d := by
    rw [← homMk_comp_homMk σ, ← Category.assoc, homMk_comp_homMk c, homMk_comp_homMk τ]
  refine ⟨y', y', w, b, Edge.id _, ha'.right_of_compStruct hd
    ((homMk_comp_homMk_eq_iff _ _ _).1 hw).some, hb, hbe, Edge.isEquivalence_id _, ?_⟩
  rw [homMk_id, Category.comp_id, homMk_comp_homMk σ]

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

/-- The variant of `ihomFamily.preservesMarked_of_forall_ρ` for sections: a section of `q` sends inert morphisms to
coCartesian edges if it sends the projections `ρ i` to coCartesian edges. -/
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
