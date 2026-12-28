/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.Stable.Invariance

/-!
# Stability is invariant under trivial fibrations

A trivial fibration `f : X ⟶ Y` creates limits and colimits, so that `X` is stable if and only if
`Y` is.

## Main results

* `SSet.isStable_iff_of_rlp`.

## References

* J. Lurie, *Higher Algebra*, Definition 1.1.1.9 and Proposition 1.1.3.4.
-/

public section

universe u

open CategoryTheory MonoidalCategory MorphismProperty Opposite Simplicial

namespace SSet

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}

/-- **Stability is invariant under trivial fibrations.** -/
theorem isStable_iff_of_rlp (hf : (monomorphisms SSet.{u}).rlp f) : X.IsStable ↔ Y.IsStable := by
  have := isSplitEpi_of_rlp_monomorphisms hf
  have hz (x : X _⦋0⦌) : Y.IsZeroVertex (f.app _ x) ↔ X.IsZeroVertex x :=
    (isZeroVertex_iff _).trans ((and_congr (isInitialVertex_app_iff_of_rlp_monomorphisms hf x)
      (isTerminalVertex_iff_of_rlp_monomorphisms hf x)).trans (isZeroVertex_iff x).symm)
  have hσ (σ : Δ[1] ⊗ Δ[1] ⟶ Y) : (σ ≫ section_ f) ≫ f = σ := by simp
  refine ⟨fun _ ↦ ⟨?_, fun q ↦ ?_, fun q ↦ ?_, fun σ ↦ ?_⟩,
    fun _ ↦ ⟨?_, fun q ↦ ?_, fun q ↦ ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hasZeroVertex_iff.1 (IsStable.hasZeroVertex (X := X))
    exact hasZeroVertex_iff.2 ⟨_, (hz x).2 hx⟩
  · obtain ⟨c, hc⟩ := IsStable.exists_isLimit (q ≫ section_ f)
    exact ⟨_, (slice.isLimit_map_iff_of_rlp hf (by simp) c).2 hc⟩
  · obtain ⟨c, hc⟩ := IsStable.exists_isColimit (q ≫ section_ f)
    exact ⟨_, (coslice.isColimit_map_iff_of_rlp hf (by simp) c).2 hc⟩
  · rw [← hσ σ, isPullbackSquare_comp_iff_of_rlp _ hf, isPushoutSquare_comp_iff_of_rlp _ hf]
    exact IsStable.isPullbackSquare_iff_isPushoutSquare _
  · obtain ⟨y, hy⟩ := hasZeroVertex_iff.1 (IsStable.hasZeroVertex (X := Y))
    obtain ⟨x, rfl⟩ := exists_app_eq_of_rlp hf y
    exact hasZeroVertex_iff.2 ⟨x, (hz x).1 hy⟩
  · obtain ⟨c, hc⟩ := IsStable.exists_isLimit (q ≫ f)
    obtain ⟨d, rfl⟩ := exists_app_eq_of_rlp
      (slice.rlp_map_of_rlp_monomorphisms q f hf (Category.id_comp _)) c
    exact ⟨d, (slice.isLimit_map_iff_of_rlp hf (Category.id_comp _) d).1 hc⟩
  · obtain ⟨c, hc⟩ := IsStable.exists_isColimit (q ≫ f)
    obtain ⟨d, rfl⟩ := exists_app_eq_of_rlp
      (coslice.rlp_map_of_rlp_monomorphisms q f hf (Category.id_comp _)) c
    exact ⟨d, (coslice.isColimit_map_iff_of_rlp hf (Category.id_comp _) d).1 hc⟩
  · intro σ
    rw [← isPullbackSquare_comp_iff_of_rlp _ hf, ← isPushoutSquare_comp_iff_of_rlp _ hf]
    exact IsStable.isPullbackSquare_iff_isPushoutSquare _

end SSet
