/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageCycles

/-!
# Degree zero of décalage on continuous cochains

For a trivial action the coefficient module identifies with degree-zero
cohomology by constant cochains, before and after décalage.
-/

public noncomputable section

namespace TopRep

open CategoryTheory ComplexShape HomologicalComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep.{max v w} k G} {a : k}
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (ha : IsSMulRegular X.V a)
  (h : ∀ g x, X.ρ g x = x)

local notation "K" => continuousInhomogeneousCochains X hX

/-- Evaluate an inhomogeneous zero-cocycle on the empty tuple. -/
def zeroCycleEval : (K).cycles 0 →ₗ[k] X.V where
  toFun z := ((K).iCycles 0 z) Fin.elim0
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := by rw [map_smul]; rfl

theorem zeroCycleEval_injective : Function.Injective (zeroCycleEval hX) := by
  intro z w e
  apply (K).moduleCat_iCycles_injective
  apply ContinuousMap.ext
  intro g
  rw [Subsingleton.elim g Fin.elim0]
  exact e

include h in
theorem zeroCycleEval_surjective : Function.Surjective (zeroCycleEval hX) := by
  intro x
  let c := ContinuousMap.const (Fin 0 → G) x
  have hc : (K).d 0 1 c = 0 := by
    ext g
    rw [continuousInhomogeneousCochains_d_zero_apply, h, sub_self]
    rfl
  refine ⟨(K).moduleCatCyclesMk c 1 (CochainComplex.next ℕ 0) hc, ?_⟩
  change ((K).iCycles 0 _) Fin.elim0 = _
  rw [iCycles_moduleCatCyclesMk]
  rfl

/-- For trivial coefficients, degree zero recovers the entire module. -/
def continuousDecalageZeroEquiv (ht : ∀ g x, X.ρ g x = x) :
    (continuousDecalage hX ha).homology 0 ≃ₗ[k] X.V :=
  (continuousDecalageZeroIso hX ha).symm.toLinearEquiv.trans
    (LinearEquiv.ofBijective (zeroCycleEval hX)
      ⟨zeroCycleEval_injective hX, zeroCycleEval_surjective hX ht⟩)

end TopRep
