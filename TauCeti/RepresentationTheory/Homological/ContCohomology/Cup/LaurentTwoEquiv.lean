/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.LaurentDegreeTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.PadicDetection

/-!
# Second cohomology of the divided Laurent tower

Alternating evaluation is an isomorphism, with inverse given by sums of
coordinate cups. The comparison is integral and allows the prime two.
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

local notation "hA" => continuous_integralLaurent ι hR
local notation "ra" => integralLaurent_regular ι hR hξ

theorem laurentPairEval_injective : Function.Injective (laurentPairEval ι hR hζ hc hξ) := by
  have : IsAdicComplete P A :=
    Ideal.isAdicComplete_extendedIdealCompletion P (Submodule.fg_span_singleton _)
  have : T2Space (integralLaurent ι hR).V := Ideal.t2Space_adicModuleTopology (M := A) P
  have : IsAdicComplete P (integralLaurent ι hR).V := inferInstanceAs (IsAdicComplete P A)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let e := laurentTowerDecalageIso ι hR hζ hc hξ 2
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_zero]
  apply eq_zero_of_padicDecalageAlt hA (integralLaurent_action ι hR) ra
    (I := P) rfl (Submodule.fg_span_singleton _) (Ideal.subset_span (Set.mem_singleton _))
  intro i j hij
  have h := congrFun hx ⟨(i, j), hij⟩
  rw [laurentPairEval_apply, laurentTowerAlt_apply] at h
  exact h

/-- One copy of the completed integral Laurent algebra for each increasing pair. -/
def laurentTowerDecalageTwo : (B).homology 2 ≃ₗ[R] (Pairs → A) :=
  LinearEquiv.ofBijective (laurentPairEval ι hR hζ hc hξ)
    ⟨laurentPairEval_injective ι hR hζ hc hξ, laurentPairEval_surjective ι hR hζ hc hξ⟩

theorem laurentTowerDecalageTwo_symm (b : Pairs → A) :
    (laurentTowerDecalageTwo ι hR hζ hc hξ).symm b = laurentPairSum ι hR hζ hc hξ b :=
  (laurentTowerDecalageTwo ι hR hζ hc hξ).symm_apply_eq.mpr
    (laurentPairEval_sum ι hR hζ hc hξ b).symm

theorem laurentTowerDecalageTwo_cup (x y : (B).homology 1) (ij : Pairs) :
    laurentTowerDecalageTwo ι hR hζ hc hξ (μ x y) ij =
      E x ij.val.1 * E y ij.val.2 - E x ij.val.2 * E y ij.val.1 :=
  (laurentPairEval_apply ι hR hζ hc hξ _ ij).trans
    (laurentTowerAlt_cup ι hR hζ hc hξ x y _ _)

end TopRep
