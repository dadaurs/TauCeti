/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families

/-!
# The Segal condition along a family of simplices

The Segal condition for a family of edges with a common source only depends on the underlying
`1`-simplices, and it does not change if the family is reindexed along a bijection. We state it for
families of `1`-simplices, which avoids the transport of edges along equalities of their endpoints.

## Main definitions

* `SSet.IsSegalFamily q s e`: the `1`-simplices `e i` start at `s`, and `q` satisfies the Segal
  condition along them.
-/

public section

universe v v' u

open CategoryTheory Limits Simplicial

namespace SSet

variable {Y B : SSet.{u}} {ι : Type v} {ι' : Type v'}

/-- The Segal condition does not change if the family is reindexed along a bijection. -/
theorem IsSegalAlong.reindex {q : Y ⟶ B} [InnerFibration q] {s : B _⦋0⦌} {r : ι → B _⦋0⦌}
    {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber q (r i) : SSet)] (h : IsSegalAlong q e)
    (σ : ι' ≃ ι) [HasProduct fun i ↦ (fiber q (r (σ i)) : SSet)] :
    IsSegalAlong q fun i ↦ e (σ i) := by
  obtain ⟨T, hT⟩ := (isSegalAlong_iff _ _).1 h
  refine (isSegalAlong_iff _ _).2 ⟨fun i ↦ T (σ i), ?_⟩
  let d : (∏ᶜ fun i ↦ (fiber q (r i) : SSet)) ≅ ∏ᶜ fun i ↦ (fiber q (r (σ i)) : SSet) :=
    (Pi.whiskerEquiv σ fun i ↦ Iso.refl _).symm
  refine (QCat.IsCategoricalEquivalence.iff_of_comm_iso (Iso.refl _) d ?_).1 hT
  refine Pi.hom_ext _ _ fun i ↦ ?_
  simp [d]

/-- The `1`-simplices `e i` have the common source `s`, and `q` satisfies the Segal condition along
them. -/
def IsSegalFamily (q : Y ⟶ B) [InnerFibration q] [Finite ι] (s : B _⦋0⦌) (e : ι → B _⦋1⦌) : Prop :=
  ∃ (r : ι → B _⦋0⦌) (e' : ∀ i, Edge s (r i)), (∀ i, (e' i).edge = e i) ∧ IsSegalAlong q e'

variable {q : Y ⟶ B} [InnerFibration q] [Finite ι]

lemma IsSegalAlong.isSegalFamily {s s' : B _⦋0⦌} {r : ι → B _⦋0⦌} {e : ∀ i, Edge s (r i)}
    (h : IsSegalAlong q e) (hs : s = s') {e' : ι → B _⦋1⦌} (he : ∀ i, (e i).edge = e' i) :
    IsSegalFamily q s' e' := by
  subst hs
  exact ⟨r, e, he, h⟩

namespace IsSegalFamily

lemma isSegalAlong {s s' : B _⦋0⦌} {e : ι → B _⦋1⦌} (h : IsSegalFamily q s e)
    {r : ι → B _⦋0⦌} (e' : ∀ i, Edge s' (r i)) (hs : s = s') (he : ∀ i, (e' i).edge = e i) :
    IsSegalAlong q e' := by
  subst hs
  obtain ⟨r', e'', he', h⟩ := h
  exact h.of_edge_eq fun i ↦ (he' i).trans (he i).symm

lemma reindex [Finite ι'] {s : B _⦋0⦌} {e : ι → B _⦋1⦌} (h : IsSegalFamily q s e) (σ : ι' ≃ ι) :
    IsSegalFamily q s fun i ↦ e (σ i) := by
  obtain ⟨r, e', he, h⟩ := h
  exact (h.reindex σ).isSegalFamily rfl fun i ↦ he (σ i)

/-- The Segal condition along a family of edges can be checked after base change. -/
theorem map_of_isPullback {Y' B' : SSet.{u}} {t : Y' ⟶ Y} {q : Y ⟶ B} {q' : Y' ⟶ B'} {b : B' ⟶ B}
    [CoCartesianFibration q] [InnerFibration q'] (sq : IsPullback t q' q b) {s : B' _⦋0⦌}
    {e : ι → B' _⦋1⦌} (h : IsSegalFamily q' s e) :
    IsSegalFamily q (b.app _ s) fun i ↦ b.app _ (e i) := by
  obtain ⟨r, e', he, h⟩ := h
  let T i := (CoCartesianFibration.exists_transport q ((e' i).map b)).some
  refine IsSegalAlong.isSegalFamily (e := fun i ↦ (e' i).map b) ?_ rfl fun i ↦ ?_
  · exact (isSegalAlong_iff _ _).2 ⟨T,
      (CoCartesianTransport.isCategoricalEquivalence_piFunctor_baseChange_iff T sq).1
        (h.isCategoricalEquivalence_piFunctor _)⟩
  · rw [Edge.map_edge, he]

end IsSegalFamily

end SSet
