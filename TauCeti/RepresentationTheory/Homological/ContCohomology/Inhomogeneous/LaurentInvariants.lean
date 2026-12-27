/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.FixedPadicWeights
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegralLaurentTower

/-!
# Invariants of the completed Laurent tower

Over a complete adic domain the fixed subalgebra of the root tower is the
canonical image of the completed ordinary Laurent algebra. The integral
coefficient projection is the inverse on fixed vectors.
-/

public noncomputable section

namespace TopRep

open PadicInt CategoryTheory AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "P" => Ideal.span {(p : R)}
local notation "W" => ι → Localization.Away (p : ℤ)
local notation "a[" x "]" => LaurentWeightPresentation.choose x

/-- The root tower contains the completed original torus as a subalgebra. -/
theorem laurentTowerInclusion_injective :
    Function.Injective (laurentTowerInclusion ι hR hζ hc).hom :=
  Function.LeftInverse.injective (laurentTowerProjection_inclusion ι hR hζ hc)

variable [IsDomain R]

/-- Invariants are exactly the image of the canonical inclusion. -/
theorem laurentTower_fixed_iff (b : (laurentTower ι hR hζ hc).V) :
    (∀ g, (laurentTower ι hR hζ hc).ρ g b = b) ↔
      ∃ u, (laurentTowerInclusion ι hR hζ hc).hom u = b := by
  classical
  constructor
  · intro hb
    let e := laurentTowerIso ι hR hζ hc
    have h : ∀ g, (laurentWeights ι hR hζ).ρ g (e.hom.hom b) = e.hom.hom b :=
      fun g ↦ (e.hom.hom.isIntertwining g b).symm.trans (congrArg e.hom.hom (hb g))
    let Y := fun x : W ↦ padicWeight R (hζ a[x].level).pow_eq_one a[x].residue
    let s := adicSubsumProjection P hR Y (fun x ↦ a[x].residue = 0)
    let v := s.hom (e.hom.hom b)
    let d := completedReindexEquiv P (integralExponentEquiv p ι)
    let u : (integralLaurent ι hR).V := d.symm v
    refine ⟨u, ?_⟩
    apply (completedCoefficientEquiv (M := W) P).injective
    rw [laurentTowerInclusion_apply]
    refine (completedCoefficientEquiv_mapDomain P (integralExponentEquiv p ι)
      (integralExponent p ι) (integralExponentEquiv_val p ι) (d.symm v)).trans ?_
    have hd : completedReindexEquiv P (integralExponentEquiv p ι) (d.symm v) = v :=
      d.apply_symm_apply v
    rw [hd]
    refine (adicSubsumInclusion_apply P hR Y (fun x ↦ a[x].residue = 0) v).symm.trans ?_
    exact (integralPadicWeights_retract_fixed hR (fun x : W ↦ hζ a[x].level)
      (fun x ↦ a[x].residue) _ h).trans (laurentTowerIso_hom_apply ι hR hζ hc b)
  · rintro ⟨u, rfl⟩ g
    exact ((laurentTowerInclusion ι hR hζ hc).hom.isIntertwining g u).symm.trans
      (congrArg _ (integralLaurent_action ι hR g u))

/-- The integral projection is an inverse on the invariant submodule. -/
theorem laurentTower_retract_fixed (b : (laurentTower ι hR hζ hc).V)
    (hb : ∀ g, (laurentTower ι hR hζ hc).ρ g b = b) :
    (laurentTowerInclusion ι hR hζ hc).hom ((laurentTowerProjection ι hR hζ hc).hom b) = b := by
  obtain ⟨u, rfl⟩ := (laurentTower_fixed_iff ι hR hζ hc b).mp hb
  rw [laurentTowerProjection_inclusion]

local notation "A" => AddMonoidAlgebra R (ι → ℤ)
local notation "B" => AddMonoidAlgebra R (ι → Localization.Away (p : ℤ))

/-- The subalgebra fixed by every lattice element. -/
def laurentTowerInvariants (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n))
    (hc : ∀ n, ζ (n + 1) ^ p = ζ n) :
    Subalgebra R (Ideal.extendedIdealCompletion P B) :=
  ⨅ g, AlgHom.equalizer (completedLaurentAction (ι := ι) hζ hc P g) (AlgHom.id R _)

include hR in
/-- The fixed subalgebra is the range of the map induced by the integral exponent lattice. -/
theorem laurentTower_range :
    (Ideal.extendedIdealCompletionMap P (mapDomainAlgHom R R (integralExponent p ι))).range =
      laurentTowerInvariants ι hζ hc := by
  ext b
  rw [laurentTowerInvariants, Algebra.mem_iInf]
  simp only [AlgHom.mem_equalizer, AlgHom.id_apply]
  refine Iff.trans ?_ (laurentTower_fixed_iff ι hR hζ hc b).symm
  exact exists_congr fun u ↦ (congrArg (· = b)
    (laurentTowerInclusion_apply ι hR hζ hc u).symm).to_iff

/-- The completed ordinary Laurent algebra identifies with the fixed subalgebra. -/
def laurentTowerInvariantsEquiv (hR : t = (Ideal.span {(p : R)}).adicTopology) :
    Ideal.extendedIdealCompletion P A ≃ₐ[R] laurentTowerInvariants ι hζ hc :=
  let f := Ideal.extendedIdealCompletionMap P (mapDomainAlgHom R R (integralExponent p ι))
  have hf : Function.Injective f := by
    intro x y h
    apply laurentTowerInclusion_injective ι hR hζ hc
    exact (laurentTowerInclusion_apply ι hR hζ hc x).trans
      (h.trans (laurentTowerInclusion_apply ι hR hζ hc y).symm)
  (AlgEquiv.ofInjective f hf).trans (Subalgebra.equivOfEq _ _ (laurentTower_range ι hR hζ hc))

end TopRep
