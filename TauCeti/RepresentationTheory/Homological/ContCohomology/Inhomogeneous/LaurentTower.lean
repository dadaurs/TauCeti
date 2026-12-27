/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.CompletedLaurentAction
public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicAlgebra
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegralPadicWeights

/-!
# Diagonalization of the completed Laurent tower

The lattice action on the completed Laurent algebra becomes the completed sum
of finite characters in coefficient coordinates. This identifies the action as
a jointly continuous representation, including at unbounded denominators.
-/

public noncomputable section

namespace TopRep

open PadicInt AddMonoidAlgebra CategoryTheory DirectSum

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)

local notation "L[" m "]" => Localization.Away (m : ℤ)
local notation "P" => Ideal.span {(p : R)}
local notation "W" => ι → L[p]
local notation "a[" x "]" => LaurentWeightPresentation.choose x

/-- The action on the p-adically completed algebra of fractional Laurent monomials. -/
abbrev laurentTower (hR : t = (Ideal.span {(p : R)}).adicTopology)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n) :=
  adicAlgebraAction P hR (completedLaurentAction (ι := ι) hζ hc P)

/-- The completed sum of the individual Laurent characters. -/
abbrev laurentWeights (hR : t = (Ideal.span {(p : R)}).adicTopology)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) :=
  completedPadicWeights hR (fun x : W ↦ hζ a[x].level) (fun x ↦ a[x].residue)

/-- The coefficient expansion intertwines the ring action and the diagonal action. -/
theorem laurentTower_intertwining (g : Multiplicative (ι → ℤ_[p]))
    (b : (laurentTower ι hR hζ hc).V) :
    completedCoefficientEquiv P ((laurentTower ι hR hζ hc).ρ g b) =
      (laurentWeights ι hR hζ).ρ g (completedCoefficientEquiv P b) := by
  let Y := fun x : W ↦ padicWeight R (hζ a[x].level).pow_eq_one a[x].residue
  change completedCoefficientEquiv P (completedLaurentAction hζ hc P g b) =
    adicLmap P (fun x ↦ ((Y x).ρ g).toLinearMap) (completedCoefficientEquiv P b)
  rw [completedLaurentAction_apply, laurentAction_apply]
  refine (completedCoefficientEquiv_twist P (laurentEvaluation hζ hc g) b).trans ?_
  congr 2
  funext x
  apply LinearMap.ext
  intro r
  change laurentEvaluation hζ hc g (Multiplicative.ofAdd x) * r = (Y x).ρ g r
  rw [laurentEvaluation_apply, laurentWeightCharacter_eq hζ hc a[x]]
  exact (padicWeight_apply R (hζ a[x].level).pow_eq_one a[x].residue g r).symm

/-- Coefficient expansion as an isomorphism of topological representations. -/
def laurentTowerIso : laurentTower ι hR hζ hc ≅ laurentWeights ι hR hζ :=
  isoOfContinuousEquiv (completedCoefficientEquiv (M := W) P)
    (LinearMap.continuous_adicModuleTopology _ P)
    (LinearMap.continuous_adicModuleTopology _ P)
    (laurentTower_intertwining ι hR hζ hc)

theorem laurentTowerIso_hom_apply (b : (laurentTower ι hR hζ hc).V) :
    (laurentTowerIso ι hR hζ hc).hom.hom b = completedCoefficientEquiv P b :=
  isoOfContinuousEquiv_hom_apply _ _ _ (laurentTower_intertwining ι hR hζ hc) b

theorem laurentTowerIso_inv_apply (x : (laurentWeights ι hR hζ).V) :
    (laurentTowerIso ι hR hζ hc).inv.hom x = (completedCoefficientEquiv (M := W) P).symm x :=
  isoOfContinuousEquiv_inv_apply _ _ _ (laurentTower_intertwining ι hR hζ hc) x

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The completed action is jointly continuous in the lattice and the algebra. -/
theorem continuous_laurentTower :
    Continuous fun q : Multiplicative (ι → ℤ_[p]) × (laurentTower ι hR hζ hc).V ↦
      (laurentTower ι hR hζ hc).ρ q.1 q.2 :=
  continuous_action_of_iso (laurentTowerIso ι hR hζ hc)
    (continuous_completedPadicWeights hR (fun x : W ↦ hζ a[x].level) (fun x ↦ a[x].residue))

/-- The cyclotomic difference is regular on the completed Laurent algebra. -/
theorem laurentTower_regular [IsDomain R] [CharZero R]
    {ξ : R} (hξ : IsPrimitiveRoot ξ p) :
    IsSMulRegular (laurentTower ι hR hζ hc).V (ξ - 1) :=
  regular_of_iso (laurentTowerIso ι hR hζ hc)
    (completedPadicWeights_regular hR (fun x : W ↦ hζ a[x].level) (fun x ↦ a[x].residue) hξ)

end TopRep
