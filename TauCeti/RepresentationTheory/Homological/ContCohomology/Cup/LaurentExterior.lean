/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.LaurentTwoEquiv
public import TauCeti.LinearAlgebra.ExteriorPower.PairCoordinates

/-!
# The exterior square comparison for the completed torus

The second cohomology of the divided tower complex is the exterior square of
the degree-one coordinate module over the completed Laurent algebra. This
comparison takes continuous cups to wedges, including at the prime two.
-/

public noncomputable section

namespace TopRep

open CategoryTheory TauCeti exteriorPower

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R] [T2Space R]
  {ξ : R} (hξ : IsPrimitiveRoot ξ p)

local notation "hB" => continuous_laurentTower ι hR hζ hc
local notation "rb" => laurentTower_regular ι hR hζ hc hξ

variable [LinearOrder ι]

local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (ι → ℤ))
local notation "B" => laurentTowerDecalage ι hR hζ hc hξ
local notation "E" => laurentTowerDecalageOne ι hR hζ hc hξ
local notation "μ" => TopPairing.decalageCup (laurentTowerPairing ι hR hζ hc)
  hB hB hB rb rb rb 1 1

/-- The exterior square description of toric degree two. -/
def laurentTowerExteriorTwo : (B).homology 2 ≃ₗ[R] (⋀[A]^2 (ι → A)) :=
  (laurentTowerDecalageTwo ι hR hζ hc hξ).trans
    ((pairCoordinates A ι).symm.restrictScalars R)

theorem laurentTowerExteriorTwo_cup (x y : (B).homology 1) :
    laurentTowerExteriorTwo ι hR hζ hc hξ (μ x y) = ιMulti A 2 ![E x, E y] := by
  apply (pairCoordinates A ι).injective
  change pairCoordinates A ι ((pairCoordinates A ι).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  funext ij
  rw [pairCoordinates_ιMulti]
  exact laurentTowerDecalageTwo_cup ι hR hζ hc hξ x y ij

theorem laurentTowerCup_self (x : (B).homology 1) : μ x x = 0 := by
  apply (laurentTowerDecalageTwo ι hR hζ hc hξ).injective
  funext ij
  rw [laurentTowerDecalageTwo_cup, map_zero, Pi.zero_apply, mul_comm, sub_self]

end TopRep
