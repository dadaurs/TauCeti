/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic

/-!
# The Picard group of the perfection

Let `X` be a quasi-compact quasi-separated scheme over `𝔽_p`. Pullback along `X^perf ⟶ X` identifies
the Picard group of the perfection with `Pic(X)[1/p]`. Indeed `X^perf` is the limit of the Frobenius
tower `⋯ ⟶ X ⟶ X`, so `Pic(X^perf)` is the colimit of the groups `Pic(X)` along Frobenius pullback,
and Frobenius pullback is multiplication by `p` on `Pic(X)`.

It follows that a line bundle on a scheme `X` over `𝔽_p` is ample if and only if its pullback to
`X^perf` is ample: if the latter is ample, then so is the pullback of the bundle to some stage of
the Frobenius tower, which is a power of it. No finiteness condition on `X` is needed, since a
scheme with an ample line bundle is quasi-compact and quasi-separated and `X^perf ⟶ X` is a
homeomorphism.

The Picard group is written multiplicatively in
`TauCeti.AlgebraicGeometry.LineBundleClass`. The localization is that of the additive version, a
`ℤ`-module, along `AlgebraicGeometry.Scheme.Hom.picardPullbackLinearMap`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.bijective_pow_of_isPerfect`: on a perfect scheme, the
  `p ^ n`-th power map of the Picard group is bijective.
* `TauCeti.AlgebraicGeometry.LineBundleClass.exists_pullback_fromPerfection_eq_pow` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_fromPerfection_eq_iff`: the image and the
  kernel of `Pic(X) → Pic(X^perf)`, up to powers of `p`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isLocalizedModule_away_pullback_fromPerfection`:
  `Pic(X^perf)` is the localization of `Pic(X)` away from `p`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_pullback_fromPerfection_iff`: a class on `X` is
  ample exactly when its pullback to `X^perf` is.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemmas 3.5 and 3.6.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]

variable (X p) in
/-- On a perfect scheme the `p ^ n`-th power map of the Picard group is bijective, since it is
pullback along the `n`-fold absolute Frobenius, an automorphism. -/
theorem bijective_pow_of_isPerfect [Scheme.IsPerfect X p] (n : ℕ) :
    Function.Bijective fun a : LineBundleClass X ↦ a ^ p ^ n := by
  have hX : (p : Γ(X, ⊤)) = 0 := Scheme.IsPerfect.natCast_eq_zero
  convert (pullbackEquiv (asIso (X.iterateFrobenius p hX n))).bijective using 2 with a
  simp

section Perfection

variable (hX : (p : Γ(X, ⊤)) = 0)

/-- The pullback of a class `a` to the perfection along the projection `X^perf ⟶ X` to the `n`-th
stage of the Frobenius tower is a `p ^ n`-th root of its pullback along the structure morphism. -/
theorem pullback_fromPerfectionStage_pow (n : ℕ) (a : LineBundleClass X) :
    pullback (X.fromPerfectionStage p hX n) a ^ p ^ n = pullback (X.fromPerfection p hX) a := by
  rw [← pullback_pow, ← pullback_iterateFrobenius hX, pullback_comp,
    Scheme.fromPerfectionStage_iterateFrobenius]

variable {hX}

/-- Every line-bundle class on the perfection of a quasi-compact quasi-separated scheme `X` over
`𝔽_p` is the pullback of a class on `X` along one of the projections `X^perf ⟶ X` to the stages of
the Frobenius tower. -/
theorem exists_pullback_fromPerfectionStage_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (b : LineBundleClass (X.perfection p hX)) :
    ∃ (n : ℕ) (a : LineBundleClass X), pullback (X.fromPerfectionStage p hX n) a = b := by
  obtain ⟨L, rfl⟩ := mk_surjective b
  obtain ⟨i, M, ⟨e⟩⟩ :=
    (X.isLimitPerfectionCone p hX).exists_pullback_obj_iso_of_invertibleSheaf L
  exact ⟨i.unop.down, mk M, (pullback_mk _ M).trans
    (mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso e⟩)⟩

/-- **Line bundles on the perfection descend after a `p`-power.** For a quasi-compact
quasi-separated scheme `X` over `𝔽_p`, every line-bundle class on `X^perf` has a `p ^ n`-th power
that is the pullback of a class on `X`. -/
theorem exists_pullback_fromPerfection_eq_pow [CompactSpace X] [QuasiSeparatedSpace X]
    (b : LineBundleClass (X.perfection p hX)) :
    ∃ (n : ℕ) (a : LineBundleClass X), pullback (X.fromPerfection p hX) a = b ^ p ^ n := by
  obtain ⟨n, a, rfl⟩ := exists_pullback_fromPerfectionStage_eq b
  exact ⟨n, a, (pullback_fromPerfectionStage_pow hX n a).symm⟩

/-- **The kernel of pullback to the perfection.** Two line-bundle classes on a quasi-compact
quasi-separated scheme `X` over `𝔽_p` have the same pullback to `X^perf` exactly when some of their
`p ^ n`-th powers agree. -/
theorem pullback_fromPerfection_eq_iff [CompactSpace X] [QuasiSeparatedSpace X]
    {a b : LineBundleClass X} :
    pullback (X.fromPerfection p hX) a = pullback (X.fromPerfection p hX) b ↔
      ∃ n : ℕ, a ^ p ^ n = b ^ p ^ n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, h⟩ ↦ ?_⟩
  · rw [← X.perfectionCone_π_app_zero p hX] at h
    obtain ⟨j, _, hf⟩ :=
      (X.isLimitPerfectionCone p hX).exists_lineBundleClass_pullback_eq_pullback h
    exact ⟨_, (pullback_iterateFrobenius hX _ a).symm.trans
      (hf.trans (pullback_iterateFrobenius hX _ b))⟩
  · exact (bijective_pow_of_isPerfect (X.perfection p hX) p n).injective <| by
      simp only [← pullback_pow, h]

variable (X p hX) in
/-- **The Picard group of the perfection is `Pic(X)[1/p]`.** For a quasi-compact quasi-separated
scheme `X` over `𝔽_p`, pullback along `X^perf ⟶ X` exhibits `Pic(X^perf)` as the localization of the
`ℤ`-module `Pic(X)` away from `p`. -/
theorem isLocalizedModule_away_pullback_fromPerfection [CompactSpace X]
    [QuasiSeparatedSpace X] :
    IsLocalizedModule.Away (p : ℤ) (X.fromPerfection p hX).picardPullbackLinearMap := by
  have hsmul {Y : Scheme.{u}} (n : ℕ) (b : Additive (LineBundleClass Y)) :
      (p : ℤ) ^ n • b = Additive.ofMul (b.toMul ^ p ^ n) := by
    rw [← Nat.cast_pow, natCast_zsmul, ofMul_pow, ofMul_toMul]
  refine .mk ?_ (fun b ↦ ?_) fun a b h ↦ ?_
  · -- Multiplication by `p` on the Picard group of a perfect scheme is Frobenius pullback.
    have h : ⇑(algebraMap ℤ (Module.End ℤ (Additive (LineBundleClass (X.perfection p hX)))) p) =
        Additive.ofMul ∘ (· ^ p ^ 1) ∘ Additive.toMul := funext fun b ↦ by
      rw [Module.algebraMap_end_apply, ← pow_one (p : ℤ), hsmul]
      simp only [Function.comp_apply]
    rw [Module.End.isUnit_iff, h]
    exact Additive.ofMul.bijective.comp
      ((bijective_pow_of_isPerfect (X.perfection p hX) p 1).comp Additive.toMul.bijective)
  · obtain ⟨n, a, ha⟩ := exists_pullback_fromPerfection_eq_pow b.toMul
    exact ⟨n, .ofMul a, by rw [hsmul, ← ha, Scheme.Hom.picardPullbackLinearMap_ofMul]⟩
  · have h' := congrArg Additive.toMul h
    simp only [Scheme.Hom.toMul_picardPullbackLinearMap_apply] at h'
    obtain ⟨n, hn⟩ := pullback_fromPerfection_eq_iff.mp h'
    exact ⟨n, by rw [hsmul, hsmul, hn]⟩

/-- **Ampleness is insensitive to perfection.** A line-bundle class on a scheme `X` over `𝔽_p` is
ample exactly when its pullback to the perfection `X^perf` is ample. -/
@[simp]
theorem isAmple_pullback_fromPerfection_iff {a : LineBundleClass X} :
    (pullback (X.fromPerfection p hX) a).IsAmple ↔ a.IsAmple := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback _⟩
  -- An ample class lives on a quasi-compact quasi-separated scheme, and `X^perf ⟶ X` is a
  -- homeomorphism.
  have := h.compactSpace
  have := h.quasiSeparatedSpace
  let e := (IsUniversalHomeomorphism.isHomeomorph (X.fromPerfection p hX)).homeomorph
  have : CompactSpace X := e.compactSpace
  have : QuasiSeparatedSpace X := (quasiSeparatedSpace_congr e).mp inferInstance
  -- The pullback of `a` to a stage of the Frobenius tower is ample, and it is a power of `a`.
  rw [← X.perfectionCone_π_app_zero p hX] at h
  obtain ⟨j, _, hf⟩ := (X.isLimitPerfectionCone p hX).exists_isAmple_pullback h
  exact .of_pow (pow_pos (Fact.out : p.Prime).pos _) (pullback_iterateFrobenius hX _ a ▸ hf)

/-- A line-bundle class on a scheme `X` over `𝔽_p` is ample exactly when its pullback to the
perfection along the projection `X^perf ⟶ X` to a stage of the Frobenius tower is ample. -/
@[simp]
theorem isAmple_pullback_fromPerfectionStage_iff {n : ℕ} {a : LineBundleClass X} :
    (pullback (X.fromPerfectionStage p hX n) a).IsAmple ↔ a.IsAmple := by
  rw [← isAmple_pow_iff (pow_pos (Fact.out : p.Prime).pos n), pullback_fromPerfectionStage_pow,
    isAmple_pullback_fromPerfection_iff]

end Perfection

end TauCeti.AlgebraicGeometry.LineBundleClass
