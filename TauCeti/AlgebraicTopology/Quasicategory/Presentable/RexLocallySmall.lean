/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PostcompositionEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.SimplicialNerve.Small
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# The quasicategory of small quasicategories with small colimits is locally small

## Main results

* `SSet.isLocallySmall_rexCardinal`: `RexCardinal κ` is locally small.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SimplicialNerve Simplicial
  Opposite TauCeti

universe w u

namespace SSet

/-- The simplicial set of maps between small simplicial sets is small. -/
lemma small_sigma_ihom (A B : SSet.{u}) [Small.{w} (Σ n : ℕ, A _⦋n⦌)]
    [Small.{w} (Σ n : ℕ, B _⦋n⦌)] : Small.{w} (Σ n : ℕ, ((ihom A).obj B) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} (((ihom A).obj B) _⦋n⦌) := by
    have := small_sigma_stdSimplex.{w, u} n
    have := small_sigma_tensorObj.{w} (X := A) (Y := Δ[n])
    have : Small.{w} ((tensorLeft A).obj Δ[n] ⟶ B) := small_hom.{w} (A ⊗ Δ[n]) B
    exact small_of_injective
      (yonedaEquiv.symm.trans ((ihom.adjunction A).homEquiv _ _).symm).injective
  infer_instance

variable {κ : Cardinal.{w}}

private lemma isLocallySmall_of_representatives {C : SSet.{u}} [Quasicategory C]
    (P : C _⦋0⦌ → Prop) (h : ∀ x, ∃ y, P y ∧ ∃ e : Edge y x, e.IsEquivalence)
    (hP : ∀ x y, P x → P y → HasSmallSpaceModel.{w} (C.rightMappingSpace x y : SSet.{u})) :
    IsLocallySmall.{w} C where
  hasSmallSpaceModel x y := by
    obtain ⟨x', hx', e, he⟩ := h x
    obtain ⟨y', hy', f, hf⟩ := h y
    have := rightMappingSpace.isWeakHomotopyEquivalence_precomp y he
    have := rightMappingSpace.isWeakHomotopyEquivalence_postcomp x' _ hf
    rw [hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence (rightMappingSpace.precomp y e),
      ← hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence (rightMappingSpace.postcomp x' f)]
    exact hP x' y' hx' hy'

/-- `RexCardinal κ` is locally small. -/
instance isLocallySmall_rexCardinal :
    IsLocallySmall.{w} (RexCardinal.{w, max w u} κ : SSet.{max w u + 1}) := by
  let P (x : RexCardinal.{w, max w u} κ _⦋0⦌) : Prop :=
    ∃ (L : QCat.{max w u}) (hL : IsRexObject κ L),
    Small.{w} (Σ n : ℕ, L.obj _⦋n⦌) ∧ (vertexEquiv _).symm (rexMk L hL) = x
  refine isLocallySmall_of_representatives P (fun x ↦ ?_) ?_
  · obtain ⟨L, _, hL, e, he⟩ := exists_isEquivalence_rexCardinal x
    exact ⟨_, ⟨_, hL, small_sigma_uliftFunctor.{w} L, rfl⟩, e, he⟩
  · rintro _ _ ⟨L, hL, hL', rfl⟩ ⟨M, hM, hM', rfl⟩
    have h {A B : QCat.{max w u}} (hA : IsRexObject κ A) (hB : IsRexObject κ B)
        [Small.{w} (Σ n : ℕ, A.obj _⦋n⦌)] [Small.{w} (Σ n : ℕ, B.obj _⦋n⦌)] :
        Small.{w} (Σ n : ℕ, (sHom (rexMk A hA) (rexMk B hB) : SSet) _⦋n⦌) :=
      have := small_sigma_ihom.{w} A.obj B.obj
      small_sigma_of_mono (rexι hA hB)
    have := small_rightMappingSpace.{w} (rexMk L hL) (rexMk M hM) (by
      rintro _ (rfl | rfl) _ (rfl | rfl) <;> exact h _ _)
    exact hasSmallSpaceModel_of_small.{w, max w u + 1} _

end SSet
