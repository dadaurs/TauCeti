/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DecalageProjection
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.LaurentTower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegralLaurentTower

/-!
# Multiplicativity of the integral comparison on the divided complex

The inclusion of the completed Laurent algebra in its root tower induces a
multiplicative quasi-isomorphism after décalage. Its retraction satisfies both
projection formulas already on cochains.
-/

public section

namespace TopRep

open PadicInt CategoryTheory TauCeti TauCeti.TopPairing CochainComplex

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
local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (ι → ℤ))
local notation "B" => Ideal.extendedIdealCompletion P
  (AddMonoidAlgebra R (ι → Localization.Away (p : ℤ)))
local notation "inc" => laurentTowerInclusion ι hR hζ hc
local notation "pr" => laurentTowerProjection ι hR hζ hc
local notation "base" => integralLaurentPairing ι hR
local notation "tower" => laurentTowerPairing ι hR hζ hc

local notation "I" => continuousDecalageMap hA hB ra rb inc
local notation "J" => continuousDecalageMap hB hA rb ra pr
local notation "M" => decalageCupCochain base hA hA hA ra ra ra
local notation "N" => decalageCupCochain tower hB hB hB rb rb rb
local notation "U" => continuousDecalage hA ra
local notation "V" => continuousDecalage hB rb

omit [T2Space R] in
/-- Multiplicativity of the inclusion on divided cochains. -/
theorem laurentTowerInclusion_decalageCupCochain (m n : ℕ)
    (x : (U).X (m : ℤ)) (y : (U).X (n : ℤ)) :
    (I).f ↑(m + n) (M m n x y) = N m n ((I).f m x) ((I).f n y) := by
  refine decalageCupCochain_map base hA hA hA ra ra ra hB hB hB rb rb rb tower
    inc inc inc ?_ m n x y
  intro a b
  change A at a b
  unfold laurentTowerPairing integralLaurentPairing
  erw [adicMulPairing_apply, adicMulPairing_apply, laurentTowerInclusion_apply,
    laurentTowerInclusion_apply, laurentTowerInclusion_apply, map_mul]

omit [T2Space R] in
/-- The integral projection is a left module map on divided cochains. -/
theorem laurentTowerProjection_decalageCupCochain_left (m n : ℕ)
    (x : (U).X (m : ℤ)) (y : (V).X (n : ℤ)) :
    (J).f ↑(m + n) (N m n ((I).f m x) y) = M m n x ((J).f n y) := by
  refine decalageCupCochain_projection_left base tower hA hB ra rb inc pr ?_ m n x y
  intro a b
  change A at a
  change B at b
  unfold laurentTowerPairing integralLaurentPairing
  erw [adicMulPairing_apply, adicMulPairing_apply, laurentTowerInclusion_apply,
    ← laurentProjectionLinear_apply, ← laurentProjectionLinear_apply]
  exact laurentProjectionLinear_mul_left ι hR hζ hc _ _

omit [T2Space R] in
/-- The integral projection is a right module map on divided cochains. -/
theorem laurentTowerProjection_decalageCupCochain_right (m n : ℕ)
    (x : (V).X (m : ℤ)) (y : (U).X (n : ℤ)) :
    (J).f ↑(m + n) (N m n x ((I).f n y)) = M m n ((J).f m x) y := by
  refine decalageCupCochain_projection_right base tower hA hB ra rb inc pr ?_ m n x y
  intro b a
  change A at a
  change B at b
  unfold laurentTowerPairing integralLaurentPairing
  erw [adicMulPairing_apply, adicMulPairing_apply, laurentTowerInclusion_apply,
    ← laurentProjectionLinear_apply, ← laurentProjectionLinear_apply]
  exact laurentProjectionLinear_mul_right ι hR hζ hc _ _

end TopRep
