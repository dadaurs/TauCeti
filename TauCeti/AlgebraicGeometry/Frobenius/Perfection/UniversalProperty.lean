/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Scheme.NatCastLocus

/-!
# Universal homeomorphisms from perfect schemes are perfections

Let `p` be a prime and `Y` a scheme over `𝔽_p`. The structure morphism `Y^perf ⟶ Y` of the
perfection is a universal homeomorphism from a perfect scheme, and since universal homeomorphisms of
perfect schemes are isomorphisms (Bhatt–Scholze 2017, Lemma 3.8) it is the only one up to
isomorphism. More generally, morphisms from a perfect scheme to `Y` lift uniquely along every
universal homeomorphism `X ⟶ Y`, which for perfect `X` is the universal property of the perfection.
This does not need `p` to vanish on `Y`, since morphisms from schemes over `𝔽_p` to `Y` factor
through the closed subscheme of `Y` on which `p` vanishes.

## Main results

* `AlgebraicGeometry.Scheme.IsPerfect.isIso_homPerfectionEquiv_symm`: the lift `X ⟶ Y^perf` of a
  universal homeomorphism `X ⟶ Y` from a perfect scheme is an isomorphism.
* `AlgebraicGeometry.Scheme.IsPerfect.bijective_comp_of_isUniversalHomeomorphism`: universal
  homeomorphisms induce bijections on points with values in perfect schemes.
* `AlgebraicGeometry.Scheme.IsPerfect.exists_iso_hom_comp_eq`: two universal homeomorphisms from
  perfect schemes to the same scheme differ by an isomorphism.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Lemma 3.8.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IsPerfect

variable {p : ℕ} [Fact p.Prime] {X Y T : Scheme.{u}}

/-- **A universal homeomorphism from a perfect scheme is a perfection.** If `X` is perfect,
`f : X ⟶ Y` is a universal homeomorphism and `p` vanishes on `Y`, then the lift `X ⟶ Y^perf` of `f`
is an isomorphism. -/
theorem isIso_homPerfectionEquiv_symm [IsPerfect X p] (f : X ⟶ Y) [IsUniversalHomeomorphism f]
    (hY : (p : Γ(Y, ⊤)) = 0) : IsIso ((Y.homPerfectionEquiv p hY X).symm f) := by
  have hX : (p : Γ(X, ⊤)) = 0 := IsPerfect.natCast_eq_zero
  rw [show (Y.homPerfectionEquiv p hY X).symm f =
    inv (X.fromPerfection p hX) ≫ f.perfection p hX hY from perfection_hom_ext (by simp)]
  infer_instance

/-- The universal property when `p` vanishes on the target: the map induced by `f` on perfections is
an isomorphism. -/
private theorem bijective_comp_of_natCast_eq_zero [IsPerfect T p] (f : X ⟶ Y)
    [IsUniversalHomeomorphism f] (hY : (p : Γ(Y, ⊤)) = 0) :
    Function.Bijective fun g : T ⟶ X ↦ g ≫ f := by
  have hX : (p : Γ(X, ⊤)) = 0 := natCast_eq_zero_of_hom f hY
  convert ((Y.homPerfectionEquiv p hY T).bijective.comp
    (asIso (f.perfection p hX hY)).homToEquiv.bijective).comp
      (X.homPerfectionEquiv p hX T).symm.bijective using 1
  ext1 g
  simp

variable (p) in
/-- **Universal homeomorphisms induce bijections on points with values in perfect schemes.** If
`f : X ⟶ Y` is a universal homeomorphism, then composition with `f` is a bijection from morphisms
`T ⟶ X` to morphisms `T ⟶ Y`, for every perfect scheme `T`. If `X` is perfect, this is the universal
property of the perfection. The prime `p` need not vanish on `X` or `Y`. -/
theorem bijective_comp_of_isUniversalHomeomorphism [IsPerfect T p] (f : X ⟶ Y)
    [IsUniversalHomeomorphism f] : Function.Bijective fun g : T ⟶ X ↦ g ≫ f := by
  have hT : (p : Γ(T, ⊤)) = 0 := IsPerfect.natCast_eq_zero
  -- Morphisms from `T` to `Y` factor through the closed subscheme of `Y` on which `p` vanishes.
  obtain ⟨Y', i, _, _, hY', hi⟩ := Y.exists_isClosedImmersion_natCast_eq_zero p
  have h := bijective_comp_of_natCast_eq_zero (T := T) (pullback.snd f i) hY'
  refine ⟨fun a b hab ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hi (a ≫ f) hT
    have e : pullback.lift a g hg.symm = pullback.lift b g (hab.symm.trans hg.symm) :=
      h.1 (by simp)
    simpa using congr($e ≫ pullback.fst f i)
  · obtain ⟨g, rfl⟩ := hi g hT
    obtain ⟨a, rfl⟩ := h.2 g
    exact ⟨a ≫ pullback.fst f i, by simp [pullback.condition]⟩

variable (p) in
/-- Two universal homeomorphisms from perfect schemes to the same scheme differ by an isomorphism of
their sources. -/
theorem exists_iso_hom_comp_eq [IsPerfect X p] [IsPerfect T p] (f : X ⟶ Y) (g : T ⟶ Y)
    [IsUniversalHomeomorphism f] [IsUniversalHomeomorphism g] :
    ∃ e : X ≅ T, e.hom ≫ g = f := by
  obtain ⟨a, ha⟩ := (bijective_comp_of_isUniversalHomeomorphism p (T := X) g).2 f
  obtain ⟨b, hb⟩ := (bijective_comp_of_isUniversalHomeomorphism p (T := T) f).2 g
  dsimp only at ha hb
  exact ⟨⟨a, b, (bijective_comp_of_isUniversalHomeomorphism p f).1 (by simp [ha, hb]),
    (bijective_comp_of_isUniversalHomeomorphism p g).1 (by simp [ha, hb])⟩, ha⟩

end AlgebraicGeometry.Scheme.IsPerfect
