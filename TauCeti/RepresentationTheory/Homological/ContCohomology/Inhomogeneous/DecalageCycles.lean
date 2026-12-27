/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.WeightDecalage
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Computing décalage by continuous cocycles

When the incoming differential vanishes, cohomology consists of cocycles and
inherits scalar regularity from the coefficient module. In this case the
canonical map to the cohomology of décalage is an isomorphism.
-/

public noncomputable section

namespace TopRep

open CategoryTheory ComplexShape HomologicalComplex CochainComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep.{max v w} k G} {a : k}
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (ha : IsSMulRegular X.V a)

/-- Principal décalage of the continuous inhomogeneous complex extended by zero. -/
abbrev continuousDecalage :=
  principalDecalage ((continuousInhomogeneousCochains X hX).extend embeddingUpNat) a
    (regular_continuousCochains_extend hX ha)

local notation "K" => continuousInhomogeneousCochains X hX

/-- Cocycles identify canonically with the cohomology of décalage in degrees
with zero incoming differential. -/
def continuousDecalageCyclesIso (n : ℕ) (h : (K).d ((up ℕ).prev n) n = 0) :
    (K).cycles n ≅ (continuousDecalage hX ha).homology (n : ℤ) := by
  let L : CochainComplex (ModuleCat k) ℤ := (K).extend embeddingUpNat
  let e := (K).isoHomologyπ _ n rfl h ≪≫ ((K).extendHomologyIso embeddingUpNat (j := n) rfl).symm
  let f := L.homologyToPrincipalDecalage a (regular_continuousCochains_extend hX ha) n
  have hi : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    have hz : a • (x - y) = 0 :=
      (L.homologyToPrincipalDecalage_apply_eq_zero_iff
        (regular_continuousCochains_extend hX ha) _).mp (by rw [map_sub]; exact sub_eq_zero.mpr hxy)
    apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
    apply (K).moduleCat_iCycles_injective
    have he : a • (K).iCycles n (e.inv (x - y)) = a • (K).iCycles n (e.inv 0) := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, hz, smul_zero]
    exact ContinuousMap.ext fun q ↦ ha (DFunLike.congr_fun he q)
  have hs : Function.Surjective f :=
    L.homologyToPrincipalDecalage_surjective (regular_continuousCochains_extend hX ha) _
  exact e ≪≫ (LinearEquiv.ofBijective f.hom ⟨hi, hs⟩).toModuleIso

/-- In degree zero no condition on the action is needed. -/
def continuousDecalageZeroIso : (K).cycles 0 ≅ (continuousDecalage hX ha).homology 0 :=
  continuousDecalageCyclesIso hX ha 0 ((K).shape _ _ (by simp))

/-- For a trivial action, continuous one-cocycles survive décalage unchanged. -/
def continuousDecalageOneIso (h : ∀ g x, X.ρ g x = x) :
    (K).cycles 1 ≅ (continuousDecalage hX ha).homology 1 := by
  apply continuousDecalageCyclesIso hX ha 1
  rw [show (up ℕ).prev 1 = 0 by simp]
  ext f g
  rw [continuousInhomogeneousCochains_d_zero_apply, h, sub_self]
  rfl

/-- A divided one-cocycle maps back to the classifying ordinary one-cocycle. -/
theorem continuousDecalageOneIso_inv_π (ht : ∀ g x, X.ρ g x = x)
    (x : (continuousDecalage hX ha).cycles 1) :
    (continuousDecalageOneIso hX ha ht).inv ((continuousDecalage hX ha).homologyπ 1 x) =
      ((K).extendCyclesIso embeddingUpNat (j := 1) (j' := 1) rfl).hom
        ((principalDecalageCyclesIso a (regular_continuousCochains_extend hX ha) 1).hom x) := by
  apply (ModuleCat.mono_iff_injective (continuousDecalageOneIso hX ha ht).hom).mp inferInstance
  rw [Iso.inv_hom_id_apply]
  have he : (continuousDecalageOneIso hX ha ht).hom = (K).homologyπ 1 ≫
      ((K).extendHomologyIso embeddingUpNat (j := 1) (j' := 1) rfl).inv ≫
        homologyToPrincipalDecalage a (regular_continuousCochains_extend hX ha) 1 := by
    rw [← Category.assoc]
    rfl
  rw [he, ← Category.assoc, homologyπ_extendHomologyIso_inv, Category.assoc,
    ModuleCat.comp_apply, Iso.hom_inv_id_apply, ModuleCat.comp_apply,
    homologyToPrincipalDecalage_homologyπ_apply, Iso.hom_inv_id_apply]

end TopRep
