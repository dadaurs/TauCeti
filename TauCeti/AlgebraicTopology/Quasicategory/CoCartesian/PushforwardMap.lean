/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Pushforward
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ColimitEdges
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Functoriality of the pushforward of families

We compare pushforwards for two maps `p : X ⟶ S` and `p' : X' ⟶ S'`: a map over a map of bases which
preserves coCartesian edges preserves pushforwards, and pushforwards for a base change of `p` are
the lifts of pushforwards for `p`. We also show that fibrewise realizations are stable under base
change.

## Main results

* `SSet.IsCoCartesianPushforward.map`, `SSet.IsCoCartesianPushforward.of_isPullback`.
* `SSet.IsCoCartesianPushforward.equivalentFunctors_of_source`: equivalent families in a fibre have
  equivalent pushforwards.
* `SSet.HasFiberwiseRealizations.of_isPullback`.

## References

* J. Lurie, *Higher Topos Theory*, §2.4.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X S X' S' K : SSet.{u}} {p : X ⟶ S} {p' : X' ⟶ S'} {s t : S _⦋0⦌} {e : Edge s t}
  {s' t' : S' _⦋0⦌} {e' : Edge s' t'}

namespace IsCoCartesianPushforward

/-- Maps which preserve coCartesian edges preserve pushforwards. -/
lemma map {f : K ⟶ X} {g : K ⟶ (fiber p t : SSet)} (h : IsCoCartesianPushforward p e f g)
    {i : X ⟶ X'} {j : S ⟶ S'} (hij : i ≫ p' = p ≫ j)
    (hi : ∀ ⦃x y : X _⦋0⦌⦄ (ε : Edge x y), ε.IsCoCartesian p → (ε.map i).IsCoCartesian p')
    (he : j.app _ e.edge = e'.edge) {g' : K ⟶ (fiber p' t' : SSet)}
    (hg : g' ≫ (fiber p' t').ι = g ≫ (fiber p t).ι ≫ i) :
    IsCoCartesianPushforward p' e' (f ≫ i) g' := by
  obtain ⟨H, hH, hc⟩ := h
  refine ⟨.mk' (H.h ≫ i) (by rw [← Category.assoc, H.h₀]) (by
    rw [← Category.assoc, H.h₁, Category.assoc, hg]), ?_, fun x ↦ ?_⟩
  · refine (Category.assoc _ _ _).trans ?_
    rw [hij, reassoc_of% hH, yonedaEquiv_symm_comp, he]
  · refine (hi _ (hc x)).of_edge_eq ?_
    exact (yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv (Category.assoc _ _ _))

/-- Pushforwards for a base change are lifts of pushforwards. -/
lemma of_isPullback {i : X ⟶ X'} {j : S ⟶ S'} (sq : IsPullback i p p' j) {f : K ⟶ X}
    {g : K ⟶ (fiber p t : SSet)} (hf : f ≫ p = const s) (he : j.app _ e.edge = e'.edge)
    {g' : K ⟶ (fiber p' t' : SSet)} (hg : g' ≫ (fiber p' t').ι = g ≫ (fiber p t).ι ≫ i)
    (h : IsCoCartesianPushforward p' e' (f ≫ i) g') : IsCoCartesianPushforward p e f g := by
  obtain ⟨H, hH, hc⟩ := h
  have w : H.h ≫ p' = (snd _ _ ≫ yonedaEquiv.symm e.edge) ≫ j := by
    rw [hH, Category.assoc, yonedaEquiv_symm_comp, he]
  refine ⟨.mk' (sq.lift _ _ w) (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_), sq.lift_snd _ _ w,
    fun x ↦ ?_⟩
  · rw [Category.assoc, sq.lift_fst, H.h₀]
  · rw [Category.assoc, sq.lift_snd, hf]
    exact Edge.ι₀_snd_yonedaEquiv_symm_edge e
  · rw [Category.assoc, sq.lift_fst, H.h₁, hg, Category.assoc]
  · rw [Category.assoc, sq.lift_snd, Category.assoc, fiber.ι_comp, comp_const]
    exact Edge.ι₁_snd_yonedaEquiv_symm_edge e
  · refine .of_isPullback sq ((hc x).of_edge_eq ?_)
    have hl : H.h = sq.lift _ _ w ≫ i := (sq.lift_fst _ _ w).symm
    exact (congrArg yonedaEquiv ((congrArg (lift (const x) (𝟙 Δ[1]) ≫ ·) hl).trans
      (Category.assoc _ _ _).symm)).trans (yonedaEquiv_comp _ _)

/-- Equivalent families in a fibre have equivalent pushforwards. -/
lemma equivalentFunctors_of_source [CoCartesianFibration p] {f f' : K ⟶ (fiber p s : SSet)}
    (hf : EquivalentFunctors f f') {g g' : K ⟶ (fiber p t : SSet)}
    (h : IsCoCartesianPushforward p e (f ≫ (fiber p s).ι) g)
    (h' : IsCoCartesianPushforward p e (f' ≫ (fiber p s).ι) g') : EquivalentFunctors g g' := by
  obtain ⟨F⟩ := CoCartesianFibration.exists_transport p e
  exact (h.equivalentFunctors (F.isCoCartesianPushforward f)).trans
    ((hf.comp_right F.functor).trans ((F.isCoCartesianPushforward f').equivalentFunctors h'))

end IsCoCartesianPushforward

/-- Fibrewise realizations are stable under base change. -/
lemma HasFiberwiseRealizations.of_isPullback [S.Quasicategory] [S'.Quasicategory] {i : X ⟶ X'}
    {j : S ⟶ S'}
    (sq : IsPullback i p p' j) [InnerFibration p'] (h : HasFiberwiseRealizations p') :
    HasFiberwiseRealizations p := by
  refine hasFiberwiseRealizations_iff.2 fun b d hd ↦ ?_
  obtain ⟨ψ, hψd, hψ, hψp⟩ := hasFiberwiseRealizations_iff.1 h (j.app _ b) (d ≫ i) (by
    rw [Category.assoc, sq.w, reassoc_of% hd, const_comp])
  have w : ψ ≫ p' = const b ≫ j := by rw [hψp, const_comp]
  have h₁ : sq.lift _ _ w ≫ i = ψ := sq.lift_fst _ _ w
  have h₂ : sq.lift _ _ w ≫ p = const b := sq.lift_snd _ _ w
  refine ⟨sq.lift _ _ w, sq.hom_ext (by rw [Category.assoc, h₁, hψd])
    (by rw [Category.assoc, h₂, hd, comp_const]), .of_isPullback sq (by rwa [h₁]) ?_ ?_, h₂⟩
  · rw [h₂]
    exact simplicialShape.isColimitCocone_const _
  · rw [reassoc_of% h₁, hψp]
    exact simplicialShape.isColimitCocone_const _

end SSet
