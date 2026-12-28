/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Pushforward of families of objects along an edge

Let `p : X ⟶ S` be a coCartesian fibration and `e` an edge of `S` from `s` to `t`. A family
`g : K ⟶ X_t` is a pushforward of a family `f : K ⟶ X_s` along `e` if there is a natural
transformation from `f` to `g` over `e` whose components are coCartesian edges.

## Main definitions

* `SSet.IsCoCartesianPushforward p e f g`.

## Main results

* `SSet.IsCoCartesianPushforward.equivalentFunctors`: pushforwards are unique up to equivalence.
* `SSet.CoCartesianTransport.isCoCartesianPushforward`: transports are pushforwards.

## References

* J. Lurie, *Higher Topos Theory*, §2.4.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X S K L : SSet.{u}} (p : X ⟶ S) {s t : S _⦋0⦌} (e : Edge s t)

/-- The family `g` of objects over `t` is a pushforward of the family `f` along the edge `e`. -/
@[expose]
def IsCoCartesianPushforward (f : K ⟶ X) (g : K ⟶ (fiber p t : SSet)) : Prop :=
  ∃ H : Homotopy f (g ≫ (fiber p t).ι), H.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
    ∀ x : K _⦋0⦌, (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h))).IsCoCartesian p

variable {p e}

namespace IsCoCartesianPushforward

/-- Pushforwards are unique up to equivalence. -/
lemma equivalentFunctors [InnerFibration p] {f : K ⟶ X} {g g' : K ⟶ (fiber p t : SSet)}
    (h : IsCoCartesianPushforward p e f g) (h' : IsCoCartesianPushforward p e f g') :
    EquivalentFunctors g g' := by
  obtain ⟨H, hH, hc⟩ := h
  obtain ⟨H', hH', hc'⟩ := h'
  exact EquivalentFunctors.iff_exists_edge.2
    (Homotopy.exists_isEquivalence_of_isCoCartesian H H' hH hH' hc hc')

/-- Pushforwards are stable under precomposition. -/
lemma precomp {f : K ⟶ X} {g : K ⟶ (fiber p t : SSet)} (h : IsCoCartesianPushforward p e f g)
    (k : L ⟶ K) : IsCoCartesianPushforward p e (k ≫ f) (k ≫ g) := by
  obtain ⟨H, hH, hc⟩ := h
  refine ⟨.mk' (k ▷ _ ≫ H.h) ?_ ?_, ?_, fun x ↦ ?_⟩
  · simp
  · simp
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hH).trans (whiskerRight_snd_assoc _ _ _))
  · have h : lift (const x) (𝟙 Δ[1]) ≫ k ▷ Δ[1] ≫ H.h =
        lift (const (k.app _ x)) (𝟙 Δ[1]) ≫ H.h := by
      rw [lift_whiskerRight_assoc, const_comp]
    exact (hc (k.app _ x)).of_edge_eq (congrArg yonedaEquiv h.symm)

/-- The family that is pushed forward lies over the source of the edge. -/
lemma comp_eq {f : K ⟶ X} {g : K ⟶ (fiber p t : SSet)} (h : IsCoCartesianPushforward p e f g) :
    f ≫ p = const s := by
  obtain ⟨H, hH, -⟩ := h
  rw [← H.h₀, Category.assoc, hH]
  exact Edge.ι₀_snd_yonedaEquiv_symm_edge e

/-- The members of the families are related by coCartesian edges. -/
lemma exists_edge {f : K ⟶ X} {g : K ⟶ (fiber p t : SSet)} (h : IsCoCartesianPushforward p e f g)
    (x : K _⦋0⦌) : ∃ c : Edge (f.app _ x) (g.app _ x).val,
      c.IsCoCartesian p ∧ (c.map p).edge = e.edge := by
  obtain ⟨H, hH, hc⟩ := h
  have h' : (H.component x).edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h) :=
    H.component_edge x
  refine ⟨H.component x, (hc x).of_edge_eq h'.symm, ?_⟩
  refine (Edge.map_edge _ _).trans ((congrArg (p.app _) h').trans ?_)
  rw [← yonedaEquiv_comp, Category.assoc, hH, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

end IsCoCartesianPushforward

/-- Transports are pushforwards. -/
lemma CoCartesianTransport.isCoCartesianPushforward (T : CoCartesianTransport p e)
    (f : K ⟶ (fiber p s : SSet)) :
    IsCoCartesianPushforward p e (f ≫ (fiber p s).ι) (f ≫ T.functor) :=
  .precomp ⟨.mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy, T.homotopy_comp, T.isCoCartesian⟩ f

end SSet

end
