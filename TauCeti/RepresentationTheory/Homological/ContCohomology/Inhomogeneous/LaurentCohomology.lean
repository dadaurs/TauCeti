/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageZero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageOne
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegralLaurentTower

/-!
# Low-degree cohomology of the integral toric model

For the completed Laurent root tower the continuous complex after cyclotomic
décalage has degree zero the ordinary completed Laurent algebra and degree one
a copy of that algebra for every coordinate. The comparison uses the integral
coefficient projection and evaluation on the chosen lattice generators.
-/

public noncomputable section

namespace TopRep

open CategoryTheory

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R] [T2Space R]
  {ξ : R} (hξ : IsPrimitiveRoot ξ p)

local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (ι → ℤ))

/-- The continuous toric model after décalage by the cyclotomic difference. -/
abbrev laurentTowerDecalage :=
  continuousDecalage (continuous_laurentTower ι hR hζ hc) (laurentTower_regular ι hR hζ hc hξ)

/-- Comparison on cohomology induced by the projection to integral coefficients. -/
def laurentTowerDecalageIso (n : ℤ) :
    (laurentTowerDecalage ι hR hζ hc hξ).homology n ≅
      (continuousDecalage (continuous_integralLaurent ι hR)
        (integralLaurent_regular ι hR hξ)).homology n := by
  have := (quasiIso_laurentTower ι hR hζ hc hξ).2
  exact isoOfQuasiIsoAt (continuousDecalageMap (continuous_laurentTower ι hR hζ hc)
    (continuous_integralLaurent ι hR) (laurentTower_regular ι hR hζ hc hξ)
    (integralLaurent_regular ι hR hξ) (laurentTowerProjection ι hR hζ hc)) n

theorem laurentTowerDecalageIso_hom (n : ℤ) :
    (laurentTowerDecalageIso ι hR hζ hc hξ n).hom =
      HomologicalComplex.homologyMap (continuousDecalageMap (continuous_laurentTower ι hR hζ hc)
        (continuous_integralLaurent ι hR) (laurentTower_regular ι hR hζ hc hξ)
        (integralLaurent_regular ι hR hξ) (laurentTowerProjection ι hR hζ hc)) n := (rfl)

/-- Degree zero is the p-completed algebra of integral Laurent polynomials. -/
def laurentTowerDecalageZero :
    (laurentTowerDecalage ι hR hζ hc hξ).homology 0 ≃ₗ[R] A :=
  (laurentTowerDecalageIso ι hR hζ hc hξ 0).toLinearEquiv.trans
    (continuousDecalageZeroEquiv (continuous_integralLaurent ι hR)
      (integralLaurent_regular ι hR hξ) (integralLaurent_action ι hR))

/-- Degree one is freely parametrized by a completed Laurent expansion for each
coordinate of the torus. -/
def laurentTowerDecalageOne :
    (laurentTowerDecalage ι hR hζ hc hξ).homology 1 ≃ₗ[R] (ι → A) := by
  classical
  have : IsAdicComplete P A :=
    Ideal.isAdicComplete_extendedIdealCompletion P (Submodule.fg_span_singleton _)
  have : T2Space (integralLaurent ι hR).V := Ideal.t2Space_adicModuleTopology (M := A) P
  exact (laurentTowerDecalageIso ι hR hζ hc hξ 1).toLinearEquiv.trans
    (continuousDecalageOneEquiv (continuous_integralLaurent ι hR)
      (integralLaurent_action ι hR) hR (integralLaurent_regular ι hR hξ))

theorem laurentTowerDecalageOne_apply [DecidableEq ι]
    [T2Space (integralLaurent ι hR).V]
    (x : (laurentTowerDecalage ι hR hζ hc hξ).homology 1) (i : ι) :
    laurentTowerDecalageOne ι hR hζ hc hξ x i =
      continuousDecalageOneEquiv (continuous_integralLaurent ι hR)
        (integralLaurent_action ι hR) hR (integralLaurent_regular ι hR hξ)
          ((laurentTowerDecalageIso ι hR hζ hc hξ 1).hom x) i := by
  classical
  have he : (inferInstance : DecidableEq ι) = Classical.typeDecidableEq ι := Subsingleton.elim _ _
  cases he
  rfl

end TopRep
