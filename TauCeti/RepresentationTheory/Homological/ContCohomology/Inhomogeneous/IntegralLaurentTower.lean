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

/-- The integral projector is unchanged by reindexing the integral summands. -/
theorem laurentTower_projector (b : (laurentTower ι hR hζ hc).V) :
    (laurentTowerInclusion ι hR hζ hc).hom ((laurentTowerProjection ι hR hζ hc).hom b) =
      (integralLaurentInclusion ι hR hζ hc).hom
        ((integralLaurentProjection ι hR hζ hc).hom b) := by
  unfold laurentTowerInclusion laurentTowerProjection
  change ((_ ≫ (integralLaurentIso ι hR hζ).inv) ≫ (integralLaurentIso ι hR hζ).hom ≫
    integralLaurentInclusion ι hR hζ hc).hom b = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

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

omit [Fintype ι] [IsTopologicalRing R] [IsAdicComplete (Ideal.span {(p : R)}) R] in
theorem continuous_integralLaurent :
    Continuous fun q : Multiplicative (ι → ℤ_[p]) × (integralLaurent ι hR).V ↦
      (integralLaurent ι hR).ρ q.1 q.2 := by
  simp only [integralLaurent_action]
  exact continuous_snd

variable [IsDomain R] [CharZero R] {ξ : R}

omit [IsTopologicalRing R] [Fintype ι] [CharZero R] in
theorem integralLaurent_regular (hξ : IsPrimitiveRoot ξ p) :
    IsSMulRegular (integralLaurent ι hR).V (ξ - 1) := by
  intro x y h
  apply completedCoeff_ext (M := ι → ℤ) P
  intro m
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hξ.ne_one (Fact.out : p.Prime).one_lt))
  change (ξ - 1) • x = (ξ - 1) • y at h
  have e := congrArg (completedCoeff P m) h
  exact (map_smul (completedCoeff P m) (ξ - 1) x).symm.trans
    (e.trans (map_smul (completedCoeff P m) (ξ - 1) y))

/-- For the p-completed Laurent torus the canonical inclusion into its root tower
and the integral coefficient projection induce quasi-isomorphisms on continuous
cochains after décalage by a primitive p-th root minus one. -/
theorem quasiIso_laurentTower [T2Space R] (hξ : IsPrimitiveRoot ξ p) :
    QuasiIso (continuousDecalageMap (continuous_integralLaurent ι hR)
      (continuous_laurentTower ι hR hζ hc) (integralLaurent_regular ι hR hξ)
      (laurentTower_regular ι hR hζ hc hξ) (laurentTowerInclusion ι hR hζ hc)) ∧
    QuasiIso (continuousDecalageMap (continuous_laurentTower ι hR hζ hc)
      (continuous_integralLaurent ι hR) (laurentTower_regular ι hR hζ hc hξ)
      (integralLaurent_regular ι hR hξ) (laurentTowerProjection ι hR hζ hc)) := by
  have h := quasiIso_integralLaurent ι hR hζ hc hξ
  have hW := continuous_integralLaurentWeights ι hR hζ
  have hw := integralLaurentWeights_regular ι hR hζ hξ
  exact ⟨quasiIso_continuousDecalageMap_iso_comp _ hW _ _ hw _
      (integralLaurentIso ι hR hζ) _ h.1,
    quasiIso_continuousDecalageMap_comp_iso _ hW _ _ hw _ _
      (integralLaurentIso ι hR hζ).symm h.2⟩

end TopRep
