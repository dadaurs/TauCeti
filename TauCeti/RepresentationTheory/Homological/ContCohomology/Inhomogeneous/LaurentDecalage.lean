/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.LaurentTower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ContinuousDecalageMap

/-!
# Integral Laurent expansions after décalage

The completed Laurent algebra is acted on by the lattice through a compatible
system of primitive roots. After décalage by a primitive p-th root minus one,
both the inclusion of integral expansions and the projection onto them induce
quasi-isomorphisms on continuous cochains.
-/

public noncomputable section

namespace TopRep

open PadicInt CategoryTheory

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)

local notation "W" => ι → Localization.Away (p : ℤ)
local notation "a[" x "]" => LaurentWeightPresentation.choose x
local notation "J" => {x : W // LaurentWeightPresentation.residue a[x] = 0}

/-- Completed expansions with integral Laurent exponents. -/
abbrev integralLaurentWeights (hR : t = (Ideal.span {(p : R)}).adicTopology)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) :=
  completedPadicWeights hR (fun x : J ↦ hζ a[x.val].level) (fun x ↦ a[x.val].residue)

open Classical in
/-- Include integral expansions in the completed algebra. -/
def integralLaurentInclusion : integralLaurentWeights ι hR hζ ⟶ laurentTower ι hR hζ hc :=
  adicSubsumInclusion _ hR (fun x : W ↦ padicWeight R (hζ a[x].level).pow_eq_one a[x].residue)
    (fun x ↦ a[x].residue = 0) ≫ (laurentTowerIso ι hR hζ hc).inv

open Classical in
/-- Retain the coefficients at integral exponents. -/
def integralLaurentProjection : laurentTower ι hR hζ hc ⟶ integralLaurentWeights ι hR hζ :=
  (laurentTowerIso ι hR hζ hc).hom ≫
    adicSubsumProjection _ hR (fun x : W ↦ padicWeight R (hζ a[x].level).pow_eq_one a[x].residue)
      (fun x ↦ a[x].residue = 0)

open Classical in
/-- Coefficient expansion after integral inclusion is extension by zero. -/
theorem integralLaurentInclusion_apply (x : (integralLaurentWeights ι hR hζ).V) :
    (laurentTowerIso ι hR hζ hc).hom.hom ((integralLaurentInclusion ι hR hζ hc).hom x) =
      (adicSubsumInclusion _ hR
        (fun y : W ↦ padicWeight R (hζ a[y].level).pow_eq_one a[y].residue)
        (fun y ↦ a[y].residue = 0)).hom x := by
  unfold integralLaurentInclusion
  change ((_ ≫ (laurentTowerIso ι hR hζ hc).inv) ≫ (laurentTowerIso ι hR hζ hc).hom).hom x = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

open Classical in
/-- The integral projection selects the zero-residue coefficients after expansion. -/
theorem integralLaurentProjection_apply (b : (laurentTower ι hR hζ hc).V) :
    (integralLaurentProjection ι hR hζ hc).hom b =
      (adicSubsumProjection _ hR
        (fun y : W ↦ padicWeight R (hζ a[y].level).pow_eq_one a[y].residue)
        (fun y ↦ a[y].residue = 0)).hom ((laurentTowerIso ι hR hζ hc).hom.hom b) := (rfl)

/-- Integral projection retracts the inclusion before taking cochains. -/
theorem integralLaurentProjection_inclusion (x : (integralLaurentWeights ι hR hζ).V) :
    (integralLaurentProjection ι hR hζ hc).hom ((integralLaurentInclusion ι hR hζ hc).hom x) =
      x := by
  classical
  unfold integralLaurentProjection
  rw [TopRep.comp_apply, integralLaurentInclusion_apply, adicSubsumProjection_inclusion]

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The lattice acts trivially on integral expansions. -/
theorem integralLaurentWeights_action (g : Multiplicative (ι → ℤ_[p]))
    (x : (integralLaurentWeights ι hR hζ).V) : (integralLaurentWeights ι hR hζ).ρ g x = x :=
  integralPadicWeights_action hR (fun x : W ↦ hζ a[x].level) (fun x ↦ a[x].residue) g x

theorem continuous_integralLaurentWeights :
    Continuous fun q : Multiplicative (ι → ℤ_[p]) × (integralLaurentWeights ι hR hζ).V ↦
      (integralLaurentWeights ι hR hζ).ρ q.1 q.2 :=
  continuous_completedPadicWeights hR (fun x : J ↦ hζ a[x.val].level) (fun x ↦ a[x.val].residue)

variable [IsDomain R] [CharZero R] {ξ : R}

theorem integralLaurentWeights_regular (hξ : IsPrimitiveRoot ξ p) :
    IsSMulRegular (integralLaurentWeights ι hR hζ).V (ξ - 1) :=
  completedPadicWeights_regular hR (fun x : J ↦ hζ a[x.val].level) (fun x ↦ a[x.val].residue) hξ

/-- Décalage on continuous cochains of the completed Laurent tower discards all
fractional exponents, with explicit comparison maps in both directions. -/
theorem quasiIso_integralLaurent [T2Space R] (hξ : IsPrimitiveRoot ξ p) :
    QuasiIso (continuousDecalageMap (continuous_integralLaurentWeights ι hR hζ)
      (continuous_laurentTower ι hR hζ hc) (integralLaurentWeights_regular ι hR hζ hξ)
      (laurentTower_regular ι hR hζ hc hξ) (integralLaurentInclusion ι hR hζ hc)) ∧
    QuasiIso (continuousDecalageMap (continuous_laurentTower ι hR hζ hc)
      (continuous_integralLaurentWeights ι hR hζ) (laurentTower_regular ι hR hζ hc hξ)
      (integralLaurentWeights_regular ι hR hζ hξ) (integralLaurentProjection ι hR hζ hc)) := by
  classical
  have h := quasiIso_integralPadicWeights hR (fun x : W ↦ hζ a[x].level)
    (fun x ↦ a[x].residue) hξ
  have hW := continuous_completedPadicWeights hR (fun x : W ↦ hζ a[x].level)
    (fun x ↦ a[x].residue)
  have hw := completedPadicWeights_regular hR (fun x : W ↦ hζ a[x].level)
    (fun x ↦ a[x].residue) hξ
  exact ⟨quasiIso_continuousDecalageMap_comp_iso _ hW _ _ hw _ _
      (laurentTowerIso ι hR hζ hc).symm h.1,
    quasiIso_continuousDecalageMap_iso_comp _ hW _ _ hw _ (laurentTowerIso ι hR hζ hc) _ h.2⟩

end TopRep
