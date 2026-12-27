/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.LaurentAlternation

/-!
# A split family of degree-two Laurent classes

Cups indexed by strictly increasing coordinate pairs span a direct summand
of the second cohomology of the divided tower complex. The retraction is
alternating evaluation, also at the prime two.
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

local notation "hB" => continuous_laurentTower ι hR hζ hc
local notation "rb" => laurentTower_regular ι hR hζ hc hξ

variable [LinearOrder ι]

local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (ι → ℤ))
local notation "B" => laurentTowerDecalage ι hR hζ hc hξ
local notation "E" => laurentTowerDecalageOne ι hR hζ hc hξ
local notation "μ" => TopPairing.decalageCup (laurentTowerPairing ι hR hζ hc)
  hB hB hB rb rb rb 1 1

local notation "Pairs" => {ij : ι × ι // Prod.fst ij < Prod.snd ij}

/-- The cup supported on a single ordered pair, with the coefficient in the first factor. -/
def laurentPairCup (ij : Pairs) : A →ₗ[R] (B).homology 2 :=
  ((μ).flip ((E).symm (Pi.single ij.val.2 1))).comp
    ((E).symm.toLinearMap.comp (LinearMap.single R (fun _ ↦ A) ij.val.1))

theorem laurentTowerAlt_pairCup (ij kl : Pairs) (b : A) :
    laurentTowerAlt ι hR hζ hc hξ kl.val.1 kl.val.2
      (laurentPairCup ι hR hζ hc hξ ij b) = if kl = ij then b else 0 := by
  change laurentTowerAlt ι hR hζ hc hξ kl.val.1 kl.val.2
    (μ ((E).symm (Pi.single ij.val.1 b)) ((E).symm (Pi.single ij.val.2 1))) = _
  rw [laurentTowerAlt_cup, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  obtain ⟨⟨k, l⟩, hkl⟩ := kl
  change i < j at hij
  change k < l at hkl
  simp only [Pi.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  have h : l ≠ i ∨ k ≠ j := by
    by_contra! he
    exact (not_lt_of_ge hij.le) (he.2 ▸ he.1 ▸ hkl)
  have hz : (if l = i then b else 0) * (if k = j then (1 : A) else 0) = 0 := by
    rcases h with h | h <;> simp [h]
  rw [hz, sub_zero]
  by_cases hki : k = i <;> by_cases hlj : l = j <;> simp [hki, hlj]

/-- Form the sum of degree-two products with the given Laurent coefficients. -/
def laurentPairSum : (Pairs → A) →ₗ[R] (B).homology 2 :=
  ∑ ij : Pairs, (laurentPairCup ι hR hζ hc hξ ij).comp (LinearMap.proj ij)

/-- Simultaneous alternating evaluation in all strictly increasing pairs. -/
def laurentPairEval : (B).homology 2 →ₗ[R] (Pairs → A) :=
  LinearMap.pi fun ij ↦ laurentTowerAlt ι hR hζ hc hξ ij.val.1 ij.val.2

theorem laurentPairEval_apply (x : (B).homology 2) (ij : Pairs) :
    laurentPairEval ι hR hζ hc hξ x ij =
      laurentTowerAlt ι hR hζ hc hξ ij.val.1 ij.val.2 x := (rfl)

theorem laurentPairEval_sum (b : Pairs → A) :
    laurentPairEval ι hR hζ hc hξ (laurentPairSum ι hR hζ hc hξ b) = b := by
  funext kl
  simp only [laurentPairEval, LinearMap.pi_apply, laurentPairSum, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sum, laurentTowerAlt_pairCup]
  simp

theorem laurentPairSum_injective : Function.Injective (laurentPairSum ι hR hζ hc hξ) :=
  Function.LeftInverse.injective (laurentPairEval_sum ι hR hζ hc hξ)

theorem laurentPairEval_surjective : Function.Surjective (laurentPairEval ι hR hζ hc hξ) :=
  Function.RightInverse.surjective (laurentPairEval_sum ι hR hζ hc hξ)

end TopRep
