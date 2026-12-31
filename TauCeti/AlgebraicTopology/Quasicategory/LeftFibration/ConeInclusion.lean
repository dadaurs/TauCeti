/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Colimit
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice

/-!
# The inclusion of a weakly contractible simplicial set into its cocone

For a weakly contractible simplicial set `K`, the inclusion `K ⟶ K ⋆ Δ[0]` is left anodyne. We
factor it as a left anodyne map `K ⟶ E` and a left fibration `E ⟶ K ⋆ Δ[0]`, and show that the
fibres of the latter are weakly contractible. Over the vertices of `K` this holds because `K` is a
sieve in the cocone. The fibre over the cone point is weakly equivalent to `E`, hence to `K`.

## Main results

* `SSet.join.leftAnodyneExtensions_inl_of_isWeaklyContractible`: the inclusion is left anodyne.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.1.1.12 and Proposition 4.1.2.5.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial Opposite

namespace SSet.join

/-- The part over `K` of the cone `K ⋆ Δ[0]` is a sieve. -/
lemma rightFibration_inl (K : SSet.{u}) : RightFibration (inl K Δ[0]) := by
  have := rightFibration_range_inl_ι K
  refine .of_isPullback (p := (Subcomplex.range (inl K Δ[0])).ι) (IsPullback.of_horiz_isIso
    (fst := Subcomplex.toRange (inl K Δ[0])) (snd := inl K Δ[0]) (g := 𝟙 _) ⟨?_⟩)
  rw [Subcomplex.toRange_ι, Category.comp_id]

/-- **The inclusion of a weakly contractible simplicial set into its cocone is left anodyne.** -/
theorem leftAnodyneExtensions_inl_of_isWeaklyContractible (K : SSet.{u}) [IsWeaklyContractible K] :
    leftAnodyneExtensions (inl K Δ[0]) := by
  let d := factorizationData leftAnodyneExtensions leftFibrations (inl K Δ[0])
  have : LeftFibration d.p := ⟨d.hp⟩
  have hE : IsWeaklyContractible d.Z :=
    have := anodyneExtensions.isWeakHomotopyEquivalence
      (leftAnodyneExtensions_le_anodyneExtensions _ d.hi)
    (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence d.i).1 ‹_›
  have key : (monomorphisms SSet.{u}).rlp d.p := by
    refine (LeftFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber d.p).2 fun y ↦ ?_
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := join.exists_eq_inl_or_inr y
    · have := rightFibration_inl K
      have sq := IsPullback.of_hasPullback d.p (inl K Δ[0])
      have : LeftFibration (pullback.snd d.p (inl K Δ[0])) := .of_isPullback sq
      let s : K ⟶ pullback d.p (inl K Δ[0]) := pullback.lift d.i (𝟙 K) (by simp)
      have hs : IsPullback s (𝟙 K) (pullback.fst d.p (inl K Δ[0])) d.i := by
        refine ⟨⟨by rw [pullback.lift_fst, Category.id_comp]⟩, ⟨PullbackCone.IsLimit.mk _
          (fun c ↦ c.snd) (fun c ↦ ?_) (fun c ↦ Category.comp_id _)
          fun c m _ h ↦ (Category.comp_id _).symm.trans h⟩⟩
        rw [← cancel_mono (pullback.fst d.p (inl K Δ[0])), Category.assoc, pullback.lift_fst]
        exact c.condition.symm
      have hs' : leftAnodyneExtensions s := by
        have := RightFibration.of_isPullback sq.flip
        exact d.hi.of_isPullback hs.flip
      have h := LeftFibration.rlp_monomorphisms_of_leftAnodyneExtensions_section _ s hs'
        (pullback.lift_snd _ _ _)
      have := (LeftFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber _).1 h k
      exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
        (fiber.isoOfIsPullback sq k).hom).1 this
    · have h : const ((inr K Δ[0]).app _ k) = inr K Δ[0] := by
        rw [← const_comp]
        exact (congrArg (· ≫ inr K Δ[0]) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
          (Category.id_comp _)
      have h₁ := rightAnodyneExtensions_inr K
      rw [← h] at h₁
      have := anodyneExtensions.isWeakHomotopyEquivalence
        (rightAnodyneExtensions_le_anodyneExtensions _ (h₁.of_isPullback
          (fiber.isPullback d.p _).flip))
      exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
        (fiber d.p ((inr K Δ[0]).app _ k)).ι).2 hE
  have : HasLiftingProperty (inl K Δ[0]) d.p := key _ (.infer_property _)
  exact MorphismProperty.of_retract (P := leftAnodyneExtensions)
    (RetractArrow.ofLeftLiftingProperty d.fac) d.hi

end SSet.join
