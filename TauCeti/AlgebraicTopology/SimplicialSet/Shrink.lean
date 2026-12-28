/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# Simplicial sets with a small set of simplices

A simplicial set with a small type of simplices is the universe lift of a simplicial set in the
smaller universe (`SSet.exists_iso_uliftFunctor_obj`).
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

/-- A simplicial set whose simplices form a small type is isomorphic to the universe lift
of a simplicial set in that smaller universe. -/
theorem exists_iso_uliftFunctor_obj (K : SSet.{max w u}) [Small.{w} (Σ n : ℕ, K _⦋n⦌)] :
    ∃ L : SSet.{w}, Nonempty (uliftFunctor.{u}.obj L ≅ K) := by
  have : FunctorToTypes.Small.{w} K := by
    rintro ⟨⟨n⟩⟩
    exact small_of_injective (f := Sigma.mk (β := fun m : ℕ ↦ K _⦋m⦌) n)
      (sigma_mk_injective)
  refine ⟨FunctorToTypes.shrink.{w} K, ⟨NatIso.ofComponents
    (fun i ↦ Equiv.toIso (Equiv.ulift.trans (equivShrink.{w} (K.obj i)).symm)) ?_⟩⟩
  intro i j f
  ext x
  change (equivShrink.{w} (K.obj j)).symm (equivShrink.{w} (K.obj j)
      (K.map f ((equivShrink.{w} (K.obj i)).symm x.down))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end SSet
