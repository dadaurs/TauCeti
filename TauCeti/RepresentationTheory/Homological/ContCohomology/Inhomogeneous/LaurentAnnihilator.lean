/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegralLaurentTower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.SplitAnnihilator

/-!
# The integral comparison before décalage

The map on continuous cohomology from the completed Laurent algebra into the
root tower is split injective with cokernel killed by the cyclotomic difference.
The projection gives a preimage of every multiple by this difference.
-/

public noncomputable section

namespace TopRep

open PadicInt CategoryTheory

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "W" => ι → Localization.Away (p : ℤ)
local notation "a[" x "]" => LaurentWeightPresentation.choose x
local notation "H[" n "]" => continuousCohomologyFunctor R (Multiplicative (ι → ℤ_[p])) n

/-- Integral Laurent cohomology is a direct summand in every degree. -/
theorem laurentTower_cohomology_retract (n : ℕ)
    (x : continuousCohomology n (integralLaurent ι hR)) :
    ((H[n]).map (laurentTowerProjection ι hR hζ hc)).hom
      (((H[n]).map (laurentTowerInclusion ι hR hζ hc)).hom x) = x :=
  continuousCohomology_retract _ _ (laurentTowerProjection_inclusion ι hR hζ hc) n x

/-- A class on the completed root tower lifts from integral Laurent cohomology
after multiplication by a primitive p-th root minus one. -/
theorem laurentTower_cohomology_retract_smul [IsDomain R] [CharZero R] [T2Space R]
    {ξ : R} (hξ : IsPrimitiveRoot ξ p) (n : ℕ)
    (y : continuousCohomology n (laurentTower ι hR hζ hc)) :
    ((H[n]).map (laurentTowerInclusion ι hR hζ hc)).hom
      (((H[n]).map (laurentTowerProjection ι hR hζ hc)).hom ((ξ - 1) • y)) = (ξ - 1) • y := by
  classical
  let Y := fun x : W ↦ padicWeight R (hζ a[x].level).pow_eq_one a[x].residue
  let e := laurentTowerIso ι hR hζ hc
  let s := e.hom ≫ adicSubsumProjection _ hR Y (fun x ↦ a[x].residue ≠ 0)
  let t := adicSubsumInclusion _ hR Y (fun x ↦ a[x].residue ≠ 0) ≫ e.inv
  refine continuousCohomology_retract_smul _ _ s t ?_ n ?_ y
  · intro b
    rw [laurentTower_projector]
    have he : Function.Injective e.hom.hom := by
      apply Function.LeftInverse.injective (g := e.inv.hom)
      intro z
      change (e.hom ≫ e.inv).hom z = z
      rw [e.hom_inv_id]
      rfl
    apply he
    rw [map_add]
    unfold s t e
    rw [integralLaurentInclusion_apply, integralLaurentProjection_apply]
    have eh (z : (laurentWeights ι hR hζ).V) : e.hom.hom (e.inv.hom z) = z := by
      change (e.inv ≫ e.hom).hom z = z
      rw [e.inv_hom_id]
      rfl
    rw [TopRep.comp_apply, TopRep.comp_apply, eh]
    exact adicSubsum_decomposition _ hR Y (fun x ↦ a[x].residue = 0) _
  · exact completedPadicWeights_annihilated hR
      (fun x : {x : W // a[x].residue ≠ 0} ↦ hζ a[x.val].level)
      (fun x ↦ a[x.val].residue) hξ (fun x ↦ x.property) n

/-- The canonical map from the ordinary torus is injective in all degrees. -/
theorem laurentTower_cohomology_injective (n : ℕ) :
    Function.Injective ((H[n]).map (laurentTowerInclusion ι hR hζ hc)).hom :=
  Function.LeftInverse.injective (laurentTower_cohomology_retract ι hR hζ hc n)

/-- The kernel of integral projection, equivalently the complementary summand
in continuous cohomology, is killed by the cyclotomic difference. -/
theorem laurentTower_cohomology_ker_annihilated [IsDomain R] [CharZero R] [T2Space R]
    {ξ : R} (hξ : IsPrimitiveRoot ξ p) (n : ℕ)
    (y : continuousCohomology n (laurentTower ι hR hζ hc))
    (hy : ((H[n]).map (laurentTowerProjection ι hR hζ hc)).hom y = 0) : (ξ - 1) • y = 0 := by
  have h := laurentTower_cohomology_retract_smul ι hR hζ hc hξ n y
  rw [map_smul, hy, smul_zero, map_zero] at h
  exact h.symm

end TopRep
