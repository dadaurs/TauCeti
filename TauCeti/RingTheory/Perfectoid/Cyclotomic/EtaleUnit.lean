/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleMonoidal
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleLattice
import TauCeti.Algebra.Category.LatticePair.Basic

/-!
# The unit in the cyclotomic lattice comparison

The invariant basis vector of the tensor unit gives precisely the
standard period lattice. The calculation starts over the localization at μ
and then specializes to the chosen period ring.
-/

public section

noncomputable section

open CategoryTheory ModuleCat ModuleCat.ExtendScalars
open scoped TensorProduct MonoidalCategory

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)

/-- The μ-localized comparison takes the integral unit to the invariant unit. -/
theorem muEtaleEquiv_tensorUnit :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let M := 𝟙_ (TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S))
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    muEtaleEquiv f hf v hv hε M (oneTmul a M.carrier (1 : WittVector p S)) =
      oneTmul (a.comp (padicConstants p S)) ((etaleRealization j hj).obj M)
        (etaleRealizationUnitEquiv (ϖ := (p : WittVector p S)) j hj 1) := by
  intro j hj M a
  apply (muEtaleSpanEquiv f hf hε M).injective
  apply Subtype.ext
  erw [muEtaleEquiv_commutes, muOriginalSpanEquiv_oneTmul, muEtaleSpanEquiv_oneTmul,
    etaleRealizationι_unit_one, extendScalars_ε_apply, oneTmul_apply]

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra (WittVector p S) A] [Algebra (WittVector p S) B] [Algebra ℤ_[p] B]
  [IsScalarTower (WittVector p S) A B]
  (hB : IsUnit (algebraMap (WittVector p S) B (mu p ε)))
  (hc : algebraMap ℤ_[p] B = (algebraMap (WittVector p S) B).comp (padicConstants p S))

/-- The tensor unit has the standard lattice in the canonical invariant basis. -/
theorem etaleComparisonLattice_tensorUnit :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let M := 𝟙_ (TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S))
    etaleComparisonLattice f hf v hv hε M A B hB hc =
      Submodule.span A {(1 : B) ⊗ₜ[ℤ_[p]]
        etaleRealizationUnitEquiv (ϖ := (p : WittVector p S)) j hj 1} := by
  intro j hj M
  let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
  have h := etaleComparisonBaseChange_specialize f hf v hv hε M B hB hc
    (oneTmul a M.carrier (1 : WittVector p S))
  erw [muEtaleEquiv_tensorUnit, specialize_oneTmul, specialize_oneTmul] at h
  unfold etaleComparisonLattice
  erw [LatticePair.standardLattice_self, Units.val_one, Submodule.map_span, Set.image_singleton,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, h]

end TauCeti.Perfectoid
