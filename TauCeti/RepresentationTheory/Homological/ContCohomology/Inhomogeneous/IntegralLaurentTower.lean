/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.IntegralLaurent
public import TauCeti.RingTheory.AdicCompletion.MonoidAlgebraMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.LaurentDecalage

/-!
# The completed integral Laurent algebra inside the root tower

Reindexing by integer vectors identifies the trivial representation on the
completed ordinary Laurent algebra with the integral summand. Under this
identification its inclusion is induced by the algebra map on exponent lattices.
-/

public noncomputable section

namespace TopRep

open PadicInt AddMonoidAlgebra CategoryTheory

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)

local notation "P" => Ideal.span {(p : R)}
local notation "L" => AddMonoidAlgebra R (ι → ℤ)
local notation "W" => ι → Localization.Away (p : ℤ)

/-- The completed ordinary Laurent algebra with its trivial lattice action. -/
abbrev integralLaurent (hR : t = (Ideal.span {(p : R)}).adicTopology) :=
  adicAlgebraAction P hR (1 : Multiplicative (ι → ℤ_[p]) →*
    (Ideal.extendedIdealCompletion P L →ₐ[R] Ideal.extendedIdealCompletion P L))

omit [Fintype ι] [IsTopologicalRing R] in
theorem integralLaurent_action (g : Multiplicative (ι → ℤ_[p])) (b : (integralLaurent ι hR).V) :
    (integralLaurent ι hR).ρ g b = b := (rfl)

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The integral summand is the completion of the ordinary Laurent algebra. -/
def integralLaurentIso : integralLaurent ι hR ≅ integralLaurentWeights ι hR hζ :=
  isoOfContinuousEquiv (completedReindexEquiv P (integralExponentEquiv p ι))
    (LinearMap.continuous_adicModuleTopology _ P)
    (LinearMap.continuous_adicModuleTopology _ P)
    (fun g b ↦ by rw [integralLaurent_action, integralLaurentWeights_action])

theorem integralLaurentIso_hom_apply (b : (integralLaurent ι hR).V) :
    (integralLaurentIso ι hR hζ).hom.hom b =
      completedReindexEquiv P (integralExponentEquiv p ι) b := by
  unfold integralLaurentIso
  exact isoOfContinuousEquiv_hom_apply (X := integralLaurent ι hR)
    (Y := integralLaurentWeights ι hR hζ) _ _ _ _ b

/-- The inclusion of completed integral Laurent polynomials into the root tower. -/
def laurentTowerInclusion : integralLaurent ι hR ⟶ laurentTower ι hR hζ hc :=
  (integralLaurentIso ι hR hζ).hom ≫ integralLaurentInclusion ι hR hζ hc

/-- Projection to the completed algebra of integral Laurent polynomials. -/
def laurentTowerProjection : laurentTower ι hR hζ hc ⟶ integralLaurent ι hR :=
  integralLaurentProjection ι hR hζ hc ≫ (integralLaurentIso ι hR hζ).inv

/-- The representation map is the completion of the canonical Laurent algebra map. -/
theorem laurentTowerInclusion_apply (b : (integralLaurent ι hR).V) :
    (laurentTowerInclusion ι hR hζ hc).hom b =
      Ideal.extendedIdealCompletionMap P (mapDomainAlgHom R R (integralExponent p ι)) b := by
  classical
  apply (completedCoefficientEquiv (M := W) P).injective
  rw [← laurentTowerIso_hom_apply ι hR hζ hc, laurentTowerInclusion, TopRep.comp_apply,
    integralLaurentInclusion_apply, integralLaurentIso_hom_apply]
  let a := fun x : W ↦ LaurentWeightPresentation.choose x
  refine (adicSubsumInclusion_apply P hR (fun x : W ↦
    padicWeight R (hζ (a x).level).pow_eq_one (a x).residue) (fun x ↦ (a x).residue = 0)
      (completedReindexEquiv P (integralExponentEquiv p ι) b)).trans ?_
  exact (completedCoefficientEquiv_mapDomain P (integralExponentEquiv p ι)
    (integralExponent p ι) (integralExponentEquiv_val p ι) b).symm

/-- The projection is a left inverse on the completed algebras as modules. -/
theorem laurentTowerProjection_inclusion (b : (integralLaurent ι hR).V) :
    (laurentTowerProjection ι hR hζ hc).hom ((laurentTowerInclusion ι hR hζ hc).hom b) = b := by
  rw [laurentTowerProjection, laurentTowerInclusion, TopRep.comp_apply, TopRep.comp_apply,
    integralLaurentProjection_inclusion]
  change ((integralLaurentIso ι hR hζ).hom ≫ (integralLaurentIso ι hR hζ).inv).hom b = b
  rw [Iso.hom_inv_id]
  rfl

end TopRep
