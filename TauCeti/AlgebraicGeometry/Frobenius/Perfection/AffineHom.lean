/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Lift
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Limits.Affine.Transition
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# The perfection reflects affine and integral morphisms

Let `p` be a prime. A scheme over `𝔽_p` is affine if and only if its perfection is, and more
generally affineness passes to the target of a universal homeomorphism of schemes over `𝔽_p`. The
perfection `Y^perf` is the limit of the tower `⋯ ⟶ Y ⟶ Y ⟶ Y` of absolute Frobenius morphisms, whose
transition maps are affine, and if such a limit of quasi-compact quasi-separated schemes is affine
then so is one of the members. Hence a morphism `f` of schemes over `𝔽_p` is affine, respectively
integral, if and only if its perfection is (Bhatt–Scholze 2017, Lemma 3.4 (iii), (v)); these are the
two properties of that list which do not follow from
`AlgebraicGeometry.Scheme.Hom.perfection_mem_iff`.

## Main results

* `AlgebraicGeometry.Scheme.isAffine_of_isUniversalHomeomorphism`: the target of a universal
  homeomorphism from an affine scheme is affine if `p` vanishes on it.
* `AlgebraicGeometry.Scheme.isAffine_perfection_iff`: `X^perf` is affine exactly when `X` is.
* `AlgebraicGeometry.Scheme.Hom.isAffineHom_perfection_iff`,
  `AlgebraicGeometry.Scheme.Hom.isIntegralHom_perfection_iff`: `f^perf` is affine, respectively
  integral, exactly when `f` is.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Lemma 3.4.
* The Stacks Project, [Tag 01Z6](https://stacks.math.columbia.edu/tag/01Z6), affineness of a stage
  of a limit.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime]

/-- **Affineness descends along universal homeomorphisms in characteristic `p`.** If `f : X ⟶ Y` is
a universal homeomorphism of schemes over `𝔽_p` and `X` is affine, then `Y` is affine. No finiteness
condition is needed: the perfection of `Y` is affine and is the limit of the Frobenius tower of `Y`,
so some stage of the tower, that is `Y`, is affine. -/
theorem isAffine_of_isUniversalHomeomorphism {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsUniversalHomeomorphism f] [IsAffine X] (hY : (p : Γ(Y, ⊤)) = 0) : IsAffine Y := by
  have hX : (p : Γ(X, ⊤)) = 0 := natCast_eq_zero_of_hom f hY
  have : CompactSpace Y := f.surjective.compactSpace f.continuous
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_surjective f
  have : IsAffine (X.perfection p hX) := isAffine_of_isAffineHom (X.fromPerfection p hX)
  have hP : IsAffine (Y.perfection p hY) := .of_isIso (inv (f.perfection p hX hY))
  have : IsAffine ((Y.perfectionCone p hY).whisker frobeniusTowerIndexEquiv.functor).pt := hP
  obtain ⟨_, hi⟩ := exists_isAffine_of_isLimit _ _ (Y.isLimitPerfectionConeWhisker p hY)
  exact hi

/-- A scheme over `𝔽_p` is affine exactly when its perfection is. -/
@[simp]
theorem isAffine_perfection_iff (X : Scheme.{u}) (hX : (p : Γ(X, ⊤)) = 0) :
    IsAffine (X.perfection p hX) ↔ IsAffine X :=
  ⟨fun _ ↦ isAffine_of_isUniversalHomeomorphism (X.fromPerfection p hX) hX,
    fun _ ↦ isAffine_of_isAffineHom (X.fromPerfection p hX)⟩

namespace Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)

/-- The perfection of `f` is affine exactly when `f` is (Bhatt–Scholze 2017, Lemma 3.4 (iii)). -/
@[simp]
theorem isAffineHom_perfection_iff : IsAffineHom (f.perfection p hX hY) ↔ IsAffineHom f := by
  refine ⟨fun h ↦ ⟨fun U hU ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have : IsAffine (X.fromPerfection p hX ⁻¹ᵁ f ⁻¹ᵁ U) := by
    rw [← Hom.comp_preimage, ← perfection_fromPerfection f p hX hY, Hom.comp_preimage]
    exact (hU.preimage _).preimage _
  have : IsUniversalHomeomorphism (X.fromPerfection p hX ∣_ (f ⁻¹ᵁ U)) :=
    IsZariskiLocalAtTarget.restrict (P := @IsUniversalHomeomorphism) inferInstance _
  exact isAffine_of_isUniversalHomeomorphism (X.fromPerfection p hX ∣_ (f ⁻¹ᵁ U))
    (natCast_eq_zero_of_hom (f ⁻¹ᵁ U).ι hX)

/-- The perfection of `f` is integral exactly when `f` is (Bhatt–Scholze 2017, Lemma 3.4 (v)). -/
@[simp]
theorem isIntegralHom_perfection_iff : IsIntegralHom (f.perfection p hX hY) ↔ IsIntegralHom f := by
  rw [IsIntegralHom.iff_universallyClosed_and_isAffineHom,
    IsIntegralHom.iff_universallyClosed_and_isAffineHom, universallyClosed_perfection_iff,
    isAffineHom_perfection_iff]

end Hom

end AlgebraicGeometry.Scheme
