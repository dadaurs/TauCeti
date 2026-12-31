/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Cocompletion
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

/-!
# Completely compact generators in a larger universe

If the vertices in `P` are completely compact generators of `C`, for diagrams which are small in a
universe `w`, then their universe lifts are completely compact generators of the universe lift of
`C`, for the same class of diagrams.

## Main results

* `SSet.IsCompletelyCompactGenerating.uliftFunctor_obj`
-/

public section

universe v w u

open CategoryTheory Simplicial

namespace SSet

/-- The universe lifts of completely compact generators are completely compact generators. -/
theorem IsCompletelyCompactGenerating.uliftFunctor_obj {C : SSet.{max w u}} {P : C _⦋0⦌ → Prop}
    (hP : IsCompletelyCompactGenerating.{w, u} P) :
    IsCompletelyCompactGenerating.{w, max u v} (C := uliftFunctor.{v}.obj C)
      fun x ↦ P ((C.uliftFunctorObjEquiv.{v} _).symm x) where
  isWeakHomotopyEquivalence_map y hy K _ p a ha := by
    obtain ⟨y, rfl⟩ := (C.uliftFunctorObjEquiv.{v} _).surjective y
    rw [Equiv.symm_apply_apply] at hy
    refine isWeakHomotopyEquivalence_map_uliftFunctorObjEquiv.{w} K ha fun L _ _ φ hφ ↦ ?_
    have h := hP.isWeakHomotopyEquivalence_map y hy L _ (coslice.objEquiv.symm ⟨φ, rfl⟩)
      ((isColimitCocone_iff_of_eq rfl).1 hφ)
    have h' : ∀ ψ : {ψ : join L Δ[0] ⟶ C // join.inl L Δ[0] ≫ ψ = join.inl L Δ[0] ≫ φ},
        ψ = ⟨φ, rfl⟩ → IsWeakHomotopyEquivalence
          (comma.map (b := y) (join.inl L Δ[0]) ψ.property) → IsWeakHomotopyEquivalence
          (comma.map (i := φ) (b := y) (join.inl L Δ[0]) rfl) := by
      rintro _ rfl h
      exact h
    exact h' _ (Equiv.apply_symm_apply _ _) h
  exists_isColimit x := by
    obtain ⟨x, rfl⟩ := (C.uliftFunctorObjEquiv.{v} _).surjective x
    obtain ⟨K, _, p, a, hp, ha, rfl⟩ := hP.exists_isColimit x
    have h : join.inl _ _ ≫ uliftCocone.{v} (coslice.objEquiv a).val = uliftFunctor.{v}.map p := by
      rw [inl_uliftCocone, (coslice.objEquiv a).property]
    refine ⟨uliftFunctor.{v}.obj K, small_sigma_uliftFunctor K, uliftFunctor.{v}.map p,
      coslice.objEquiv.symm ⟨_, h⟩, fun k ↦ ?_, (isColimitCocone_iff_of_eq h).1
        ((isColimitCocone_uliftCocone_iff _).2 ((isColimitCocone_iff a).2 ha)), ?_⟩
    · obtain ⟨k, rfl⟩ := (K.uliftFunctorObjEquiv.{v} _).surjective k
      rw [uliftFunctor_map_uliftFunctorObjEquiv, Equiv.symm_apply_apply]
      exact hp k
    · rw [coslice.π_app, Equiv.apply_symm_apply, uliftCocone_apex, ← coslice.π_app]

end SSet

end
