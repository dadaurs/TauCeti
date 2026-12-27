/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicSum

/-!
# Splitting an adic sum along a subset

For a partition of the indices, restriction and extension by zero on the completed
direct sums are continuous equivariant maps. The two complementary projectors sum
to the identity, without any finiteness or completeness hypotheses on the factors.
-/

public noncomputable section

namespace TopRep

open DirectSum CategoryTheory

universe u v w

variable {R : Type u} [CommRing R] [t : TopologicalSpace R] {G : Type*} [Group G]
  {J K : Type v} (I : Ideal R) (hR : t = I.adicTopology)
  (Y : J → TopRep.{max v w} R G) (Z : K → TopRep.{max v w} R G)

/-- Complete a linear map intertwining the two diagonal actions. -/
def adicSumMap (f : (⨁ j, (Y j).V) →ₗ[R] (⨁ k, (Z k).V))
    (hf : ∀ g, f.comp (lmap fun j ↦ ((Y j).ρ g).toLinearMap) =
      (lmap fun k ↦ ((Z k).ρ g).toLinearMap).comp f) :
    adicSum I hR Y ⟶ adicSum I hR Z :=
  ConcreteCategory.ofHom (C := TopRep R G) {
    toLinearMap := (AdicCompletion.map I f).restrictScalars R
    cont := LinearMap.continuous_adicModuleTopology _ I
    isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun x ↦ by
      change AdicCompletion I (⨁ j, (Y j).V) at x
      change AdicCompletion.map I f (adicLmap I
        (fun j ↦ ((Y j).ρ g).toLinearMap) x) =
        adicLmap I (fun k ↦ ((Z k).ρ g).toLinearMap) (AdicCompletion.map I f x)
      rw [adicLmap_apply, adicLmap_apply, AdicCompletion.map_comp_apply, hf,
        AdicCompletion.map_comp_apply] }

variable (P : J → Prop) [DecidableEq J] [DecidablePred P]

private def inc : (⨁ j : Subtype P, (Y j).V) →ₗ[R] (⨁ j, (Y j).V) :=
  DirectSum.toModule R _ _ fun j ↦ lof R J (fun i ↦ (Y i).V) j.val

private def proj : (⨁ j, (Y j).V) →ₗ[R] (⨁ j : Subtype P, (Y j).V) :=
  DirectSum.toModule R _ _ fun j ↦
    if h : P j then lof R (Subtype P) (fun i ↦ (Y i).V) ⟨j, h⟩ else 0

/-- Extend a subfamily by zero, then pass to the completion. -/
def adicSubsumInclusion :
    adicSum I hR (fun j : Subtype P ↦ Y j) ⟶ adicSum I hR Y :=
  adicSumMap I hR _ _ (inc Y P) fun g ↦
    DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        lmap_lof, inc, toModule_lof, toModule_lof, lmap_lof]

omit [DecidablePred P] in
/-- The underlying completed linear map of the subfamily inclusion. -/
theorem adicSubsumInclusion_apply (x : (adicSum I hR (fun j : Subtype P ↦ Y j)).V) :
    (adicSubsumInclusion I hR Y P).hom x =
      AdicCompletion.map I (DirectSum.toModule R _ _
        (fun j : Subtype P ↦ lof R J (fun i ↦ (Y i).V) j.val)) x := (rfl)

/-- Restrict to a subfamily, then pass to the completion. -/
def adicSubsumProjection :
    adicSum I hR Y ⟶ adicSum I hR (fun j : Subtype P ↦ Y j) :=
  adicSumMap I hR _ _ (proj Y P) fun g ↦
    DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun x ↦ by
      by_cases h : P j <;> simp only [proj, LinearMap.comp_apply, lmap_lof, toModule_lof, h,
        ↓reduceDIte, LinearMap.zero_apply, map_zero]

/-- Projecting after inclusion recovers the original completed subfamily. -/
@[simp]
theorem adicSubsumProjection_inclusion (x : (adicSum I hR (fun j : Subtype P ↦ Y j)).V) :
    (adicSubsumProjection I hR Y P).hom ((adicSubsumInclusion I hR Y P).hom x) = x := by
  have h : (proj Y P).comp (inc Y P) = LinearMap.id := by
    apply DirectSum.linearMap_ext R
    intro j
    apply LinearMap.ext
    intro a
    simp [inc, proj, j.property]
  change AdicCompletion I (⨁ j : Subtype P, (Y j).V) at x
  change AdicCompletion.map I (proj Y P) (AdicCompletion.map I (inc Y P) x) = x
  rw [AdicCompletion.map_comp_apply, h, AdicCompletion.map_id]
  rfl

/-- The two complementary projectors sum to the identity on the completed sum. -/
theorem adicSubsum_decomposition (x : (adicSum I hR Y).V) :
    (adicSubsumInclusion I hR Y P).hom ((adicSubsumProjection I hR Y P).hom x) +
      (adicSubsumInclusion I hR Y (fun j ↦ ¬ P j)).hom
        ((adicSubsumProjection I hR Y (fun j ↦ ¬ P j)).hom x) = x := by
  let Q := fun j ↦ ¬ P j
  have h : (inc Y P).comp (proj Y P) + (inc Y Q).comp (proj Y Q) = LinearMap.id := by
    apply DirectSum.linearMap_ext R
    intro j
    apply LinearMap.ext
    intro a
    by_cases hj : P j <;> simp [inc, proj, Q, hj]
  change AdicCompletion I (⨁ j, (Y j).V) at x
  change AdicCompletion.map I (inc Y P) (AdicCompletion.map I (proj Y P) x) +
    AdicCompletion.map I (inc Y Q) (AdicCompletion.map I (proj Y Q) x) = x
  rw [AdicCompletion.map_comp_apply, AdicCompletion.map_comp_apply, ← LinearMap.add_apply,
    ← map_add, h, AdicCompletion.map_id]
  rfl

end TopRep
