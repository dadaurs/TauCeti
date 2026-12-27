/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DecalageAssoc
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.LaurentTower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.LaurentAnnihilator
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.LaurentCohomology

/-!
# Multiplicative toric comparison after décalage

On cohomology of décalage both directions of the integral comparison preserve
the cup product. For the inverse comparison this follows from multiplicativity
of the algebra inclusion. The projection itself need only be a linear map.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex TauCeti

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R] [T2Space R]
  {ξ : R} (hξ : IsPrimitiveRoot ξ p)

local notation "hA" => continuous_integralLaurent ι hR
local notation "hB" => continuous_laurentTower ι hR hζ hc
local notation "ra" => integralLaurent_regular ι hR hξ
local notation "rb" => laurentTower_regular ι hR hζ hc hξ
local notation "A" => continuousDecalage hA ra
local notation "B" => continuousDecalage hB rb
local notation "e[" n "]" => laurentTowerDecalageIso ι hR hζ hc hξ n
local notation "H[" n "]" => continuousCohomologyFunctor R (Multiplicative (ι → ℤ_[p])) n

/-- The inverse isomorphism on cohomology sends a lifted class to its image under
the canonical inclusion into the tower. -/
theorem laurentTowerDecalageIso_inv_toDecalage (n : ℕ)
    (x : continuousCohomology n (integralLaurent ι hR)) :
    e[n].inv (toDecalage hA ra n x) =
      toDecalage hB rb n ((H[n]).map (laurentTowerInclusion ι hR hζ hc) x) := by
  apply (ModuleCat.mono_iff_injective e[n].hom).mp inferInstance
  rw [Iso.inv_hom_id_apply, laurentTowerDecalageIso_hom, ← toDecalage_naturality]
  exact congrArg (toDecalage hA ra n) (laurentTower_cohomology_retract ι hR hζ hc n x).symm

/-- The inverse is exactly the homology map of the décalage of the algebra inclusion. -/
theorem laurentTowerDecalageIso_inv (n : ℕ) :
    e[n].inv = homologyMap
      (continuousDecalageMap hA hB ra rb (laurentTowerInclusion ι hR hζ hc)) (n : ℤ) := by
  ext x
  obtain ⟨x, rfl⟩ := toDecalage_surjective hA ra n x
  exact (laurentTowerDecalageIso_inv_toDecalage ι hR hζ hc hξ n x).trans
    (toDecalage_naturality hA hB ra rb _ n x)

local notation "baseCup" => TopPairing.decalageCup (integralLaurentPairing ι hR) hA hA hA ra ra ra
local notation "towerCup" =>
  TopPairing.decalageCup (laurentTowerPairing ι hR hζ hc) hB hB hB rb rb rb

/-- Multiplicativity of the inclusion on cohomology of décalage. -/
theorem laurentTowerDecalageIso_inv_cup (m n : ℕ)
    (x : (A).homology (m : ℤ)) (y : (A).homology (n : ℤ)) :
    e[((m + n : ℕ) : ℤ)].inv (baseCup m n x y) = towerCup m n (e[m].inv x) (e[n].inv y) := by
  obtain ⟨x, rfl⟩ := toDecalage_surjective hA ra m x
  obtain ⟨y, rfl⟩ := toDecalage_surjective hA ra n y
  rw [TopPairing.decalageCup_toDecalage, laurentTowerDecalageIso_inv_toDecalage,
    laurentTowerDecalageIso_inv_toDecalage, laurentTowerDecalageIso_inv_toDecalage,
    TopPairing.decalageCup_toDecalage, laurentTowerInclusion_cup]

/-- The integral projection is multiplicative on cohomology after décalage. -/
theorem laurentTowerDecalageIso_hom_cup (m n : ℕ)
    (x : (B).homology (m : ℤ)) (y : (B).homology (n : ℤ)) :
    e[((m + n : ℕ) : ℤ)].hom (towerCup m n x y) = baseCup m n (e[m].hom x) (e[n].hom y) := by
  apply (ModuleCat.mono_iff_injective e[((m + n : ℕ) : ℤ)].inv).mp inferInstance
  rw [laurentTowerDecalageIso_inv_cup, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply,
    Iso.hom_inv_id_apply]

end TopRep
