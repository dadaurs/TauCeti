/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.LaurentDecalage
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.PadicAlternation

/-!
# The determinant formula for the Laurent tower

The alternating coordinate of a cup of two degree-one classes after décalage
is the corresponding minor of their two coordinate vectors.
-/

public noncomputable section

namespace TopRep

open CategoryTheory TauCeti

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

variable [DecidableEq ι]

local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (ι → ℤ))
local notation "B" => laurentTowerDecalage ι hR hζ hc hξ
local notation "E" => laurentTowerDecalageOne ι hR hζ hc hξ
local notation "μ" => TopPairing.decalageCup (laurentTowerPairing ι hR hζ hc)
  hB hB hB rb rb rb 1 1

/-- Project to integral coefficients and alternate on the two coordinate generators. -/
def laurentTowerAlt (i j : ι) : (B).homology 2 →ₗ[R] A :=
  (padicDecalageAlt hA (integralLaurent_action ι hR) ra i j).comp
    (laurentTowerDecalageIso ι hR hζ hc hξ 2).hom.hom

theorem laurentTowerAlt_apply (i j : ι) (x : (B).homology 2) :
    laurentTowerAlt ι hR hζ hc hξ i j x =
      padicDecalageAlt hA (integralLaurent_action ι hR) ra i j
        ((laurentTowerDecalageIso ι hR hζ hc hξ 2).hom x) := (rfl)

theorem laurentTowerAlt_cup (x y : (B).homology 1) (i j : ι) :
    laurentTowerAlt ι hR hζ hc hξ i j (μ x y) =
      E x i * E y j - E x j * E y i := by
  have : IsAdicComplete P A :=
    Ideal.isAdicComplete_extendedIdealCompletion P (Submodule.fg_span_singleton _)
  have : T2Space (integralLaurent ι hR).V := Ideal.t2Space_adicModuleTopology (M := A) P
  change padicDecalageAlt hA (integralLaurent_action ι hR) ra i j
    ((laurentTowerDecalageIso ι hR hζ hc hξ 2).hom (μ x y)) = _
  erw [laurentTowerDecalageIso_hom_cup ι hR hζ hc hξ 1 1,
    padicDecalageAlt_cup hA (integralLaurent_action ι hR) ra hR,
    laurentTowerDecalageOne_apply, laurentTowerDecalageOne_apply,
    laurentTowerDecalageOne_apply, laurentTowerDecalageOne_apply]
  unfold integralLaurentPairing
  erw [adicMulPairing_apply, adicMulPairing_apply]
  rfl

end TopRep
