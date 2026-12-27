/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.LaurentInvariantMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.LaurentInvariants

/-!
# Linearity of integral projection over the completed base torus

Every equivariant endomorphism of the Laurent tower preserves the splitting
by integral and nonintegral exponents. Applying this to multiplication by an
integral expansion gives both projection formulas.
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
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (ι → ℤ))
local notation "B" => Ideal.extendedIdealCompletion P
  (AddMonoidAlgebra R (ι → Localization.Away (p : ℤ)))

/-- The algebra inclusion of the original completed torus. -/
abbrev laurentInclusionAlgHom (p : ℕ) (ι : Type) (R : Type*) [CommRing R] :=
  Ideal.extendedIdealCompletionMap (Ideal.span {(p : R)})
    (mapDomainAlgHom R R (integralExponent p ι))

/-- Projection onto the integral exponents as a linear map of completed algebras. -/
def laurentProjectionLinear : B →ₗ[R] A :=
  (laurentTowerProjection ι hR hζ hc).hom.toContinuousLinearMap.toLinearMap

theorem laurentProjectionLinear_apply (b : B) :
    laurentProjectionLinear ι hR hζ hc b = (laurentTowerProjection ι hR hζ hc).hom b := (rfl)

theorem laurentProjectionLinear_inclusion (a : A) :
    laurentProjectionLinear ι hR hζ hc (laurentInclusionAlgHom p ι R a) = a := by
  rw [laurentProjectionLinear_apply]
  exact (congrArg (laurentTowerProjection ι hR hζ hc).hom
    (laurentTowerInclusion_apply ι hR hζ hc a).symm).trans
      (laurentTowerProjection_inclusion ι hR hζ hc a)

theorem laurentProjectionLinear_action (g : Multiplicative (ι → ℤ_[p])) (b : B) :
    laurentProjectionLinear ι hR hζ hc (completedLaurentAction hζ hc P g b) =
      laurentProjectionLinear ι hR hζ hc b :=
  ((laurentTowerProjection ι hR hζ hc).hom.isIntertwining g b).trans
    (integralLaurent_action ι hR g _)

include hR in
theorem laurentInclusionAlgHom_fixed (g : Multiplicative (ι → ℤ_[p])) (a : A) :
    completedLaurentAction hζ hc P g (laurentInclusionAlgHom p ι R a) =
      laurentInclusionAlgHom p ι R a := by
  let u := laurentTowerInclusion ι hR hζ hc
  have e : u.hom a = laurentInclusionAlgHom p ι R a := laurentTowerInclusion_apply ι hR hζ hc a
  rw [← e]
  exact (u.hom.isIntertwining g a).symm.trans (congrArg u.hom (integralLaurent_action ι hR g a))

variable [IsDomain R]

/-- Equivariant operators compatible with the inclusion commute with integral projection. -/
theorem laurentProjectionLinear_intertwine (U : B →ₗ[R] B) (V : A →ₗ[R] A)
    (hU : ∀ g b, U (completedLaurentAction hζ hc P g b) = completedLaurentAction hζ hc P g (U b))
    (hV : ∀ a, U (laurentInclusionAlgHom p ι R a) = laurentInclusionAlgHom p ι R (V a))
    (b : B) : laurentProjectionLinear ι hR hζ hc (U b) =
      V (laurentProjectionLinear ι hR hζ hc b) := by
  let π := laurentProjectionLinear ι hR hζ hc
  have hP : (Ideal.span {(p : R)}).FG := Submodule.fg_span_singleton _
  have : IsAdicComplete P A := Ideal.isAdicComplete_extendedIdealCompletion P hP
  have hr (r : R) (hr : r ≠ 0) : IsSMulRegular A r := by
    intro x y hxy
    change r • x = r • y at hxy
    apply completedCoeff_ext P
    intro m
    apply mul_left_cancel₀ hr
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, hxy]
  apply LinearMap.congr_fun (f := π.comp U) (g := V.comp π) _ b
  apply invariantMap_ext hζ hc P hP hr
  · intro g x
    simp only [LinearMap.comp_apply, hU, π, laurentProjectionLinear_action]
  · intro g x
    simp only [LinearMap.comp_apply, π, laurentProjectionLinear_action]
  · intro x hx
    obtain ⟨a, ha⟩ := (laurentTower_fixed_iff ι hR hζ hc x).mp hx
    let a₀ : A := a
    have e : laurentInclusionAlgHom p ι R a₀ = x :=
      (laurentTowerInclusion_apply ι hR hζ hc a).symm.trans ha
    rw [← e]
    simp only [LinearMap.comp_apply, hV, π, laurentProjectionLinear_inclusion]

/-- Left multiplication by any completed integral expansion commutes with projection. -/
theorem laurentProjectionLinear_mul_left (a : A) (b : B) :
    laurentProjectionLinear ι hR hζ hc (laurentInclusionAlgHom p ι R a * b) =
      a * laurentProjectionLinear ι hR hζ hc b := by
  refine laurentProjectionLinear_intertwine ι hR hζ hc
    (LinearMap.mul R B (laurentInclusionAlgHom p ι R a)) (LinearMap.mul R A a) ?_ ?_ b
  · intro g x
    change laurentInclusionAlgHom p ι R a * _ =
      completedLaurentAction hζ hc P g (laurentInclusionAlgHom p ι R a * x)
    rw [map_mul, laurentInclusionAlgHom_fixed ι hR hζ hc]
  · intro x
    exact (map_mul (laurentInclusionAlgHom p ι R) a x).symm

/-- Right multiplication by any completed integral expansion commutes with projection. -/
theorem laurentProjectionLinear_mul_right (a : A) (b : B) :
    laurentProjectionLinear ι hR hζ hc (b * laurentInclusionAlgHom p ι R a) =
      laurentProjectionLinear ι hR hζ hc b * a := by
  refine laurentProjectionLinear_intertwine ι hR hζ hc
    ((LinearMap.mul R B).flip (laurentInclusionAlgHom p ι R a))
    ((LinearMap.mul R A).flip a) ?_ ?_ b
  · intro g x
    change _ * laurentInclusionAlgHom p ι R a =
      completedLaurentAction hζ hc P g (x * laurentInclusionAlgHom p ι R a)
    rw [map_mul, laurentInclusionAlgHom_fixed ι hR hζ hc]
  · intro x
    exact (map_mul (laurentInclusionAlgHom p ι R) x a).symm

end TopRep
