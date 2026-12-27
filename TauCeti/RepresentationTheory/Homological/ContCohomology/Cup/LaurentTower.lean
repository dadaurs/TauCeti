/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.AdicAlgebra
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Precomp
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.LaurentProjection

/-!
# Continuous cup products on the Laurent root tower

The inclusion of the original torus into its completed root tower induces a map
preserving cup products. The integral projection satisfies the left and right
projection formulas. All three identities hold in arbitrary bidegrees.
-/

public noncomputable section

namespace TopRep

open PadicInt CategoryTheory TauCeti

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)

local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (ι → ℤ))
local notation "B" => Ideal.extendedIdealCompletion P
  (AddMonoidAlgebra R (ι → Localization.Away (p : ℤ)))
local notation "H[" n "]" => continuousCohomologyFunctor R (Multiplicative (ι → ℤ_[p])) n

/-- Multiplication on the completed ordinary Laurent algebra. -/
abbrev integralLaurentPairing (hR : t = (Ideal.span {(p : R)}).adicTopology) :=
  adicMulPairing P hR (1 : Multiplicative (ι → ℤ_[p]) →* (A →ₐ[R] A))

/-- Multiplication on the completed root tower. -/
abbrev laurentTowerPairing (hR : t = (Ideal.span {(p : R)}).adicTopology)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n) :=
  adicMulPairing P hR (completedLaurentAction (ι := ι) hζ hc P)

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "inc" => laurentTowerInclusion ι hR hζ hc
local notation "pr" => laurentTowerProjection ι hR hζ hc
local notation "base" => integralLaurentPairing ι hR
local notation "tower" => laurentTowerPairing ι hR hζ hc

/-- The inclusion preserves continuous cup products. -/
theorem laurentTowerInclusion_cup (m n : ℕ)
    (x : continuousCohomology m (integralLaurent ι hR))
    (y : continuousCohomology n (integralLaurent ι hR)) :
    (H[m + n]).map inc ((base).cup m n x y) =
      (tower).cup m n ((H[m]).map inc x) ((H[n]).map inc y) := by
  refine adicMulPairing_cup_map P hR (1 : Multiplicative (ι → ℤ_[p]) →* (A →ₐ[R] A))
    (completedLaurentAction hζ hc P) inc ?_ m n x y
  intro a b
  exact (laurentTowerInclusion_apply ι hR hζ hc (a * b)).trans
    ((map_mul (laurentInclusionAlgHom p ι R) a b).trans
      (congrArg₂ (Mul.mul (α := B)) (laurentTowerInclusion_apply ι hR hζ hc a).symm
        (laurentTowerInclusion_apply ι hR hζ hc b).symm))

variable [IsDomain R]

/-- Left projection formula on the completed Laurent tower. -/
theorem laurentTowerProjection_cup_left (m n : ℕ)
    (x : continuousCohomology m (integralLaurent ι hR))
    (y : continuousCohomology n (laurentTower ι hR hζ hc)) :
    (H[m + n]).map pr ((tower).cup m n ((H[m]).map inc x) y) =
      (base).cup m n x ((H[n]).map pr y) := by
  refine TopPairing.cup_projection_left base tower inc pr ?_ m n x y
  intro a b
  change A at a
  change B at b
  unfold laurentTowerPairing integralLaurentPairing
  erw [adicMulPairing_apply, adicMulPairing_apply, laurentTowerInclusion_apply,
    ← laurentProjectionLinear_apply, ← laurentProjectionLinear_apply]
  exact laurentProjectionLinear_mul_left ι hR hζ hc a b

/-- Right projection formula on the completed Laurent tower. -/
theorem laurentTowerProjection_cup_right (m n : ℕ)
    (x : continuousCohomology m (laurentTower ι hR hζ hc))
    (y : continuousCohomology n (integralLaurent ι hR)) :
    (H[m + n]).map pr ((tower).cup m n x ((H[n]).map inc y)) =
      (base).cup m n ((H[m]).map pr x) y := by
  refine TopPairing.cup_projection_right base tower inc pr ?_ m n x y
  intro b a
  change A at a
  change B at b
  unfold laurentTowerPairing integralLaurentPairing
  erw [adicMulPairing_apply, adicMulPairing_apply, laurentTowerInclusion_apply,
    ← laurentProjectionLinear_apply, ← laurentProjectionLinear_apply]
  exact laurentProjectionLinear_mul_right ι hR hζ hc a b

end TopRep
