/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Scheme.NatCastLocus
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Universal homeomorphisms from perfect schemes are perfections

Let `p` be a prime and `Y` a scheme over `𝔽_p`. The structure morphism `Y^perf ⟶ Y` of the
perfection is a universal homeomorphism from a perfect scheme, and since universal homeomorphisms of
perfect schemes are isomorphisms (Bhatt–Scholze 2017, Lemma 3.8) it is the only one up to
isomorphism. More generally, morphisms from a perfect scheme to `Y` lift uniquely along every
universal homeomorphism `X ⟶ Y`, which for perfect `X` is the universal property of the perfection.
This does not need `p` to vanish on `Y`, since morphisms from schemes over `𝔽_p` to `Y` factor
through the closed subscheme of `Y` on which `p` vanishes.

For rings, a map `φ : A ⟶ B` such that `Spec B ⟶ Spec A` is a universal homeomorphism is `p`-radical
if `p = 0` in `A`, by `TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isPRadical`. We show that
it is enough that `p = 0` in `B`. The converse, for every `B` with `p = 0`, is
`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.SpecMap_of_isPRadical`.

## Main results

* `AlgebraicGeometry.Scheme.IsPerfect.isIso_homPerfectionEquiv_symm`: the lift `X ⟶ Y^perf` of a
  universal homeomorphism `X ⟶ Y` from a perfect scheme is an isomorphism.
* `AlgebraicGeometry.Scheme.IsPerfect.bijective_comp_of_isUniversalHomeomorphism`: universal
  homeomorphisms induce bijections on points with values in perfect schemes.
* `CommRingCat.isPRadical_of_isUniversalHomeomorphism`: ring maps to rings in which `p = 0` whose
  spectrum is a universal homeomorphism are `p`-radical.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Lemma 3.8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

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

/-- **A map to a ring in which `p = 0` whose spectrum is a universal homeomorphism is
`p`-radical.** This is `TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isPRadical` without the
assumption that `p` vanishes in the source. If the target is perfect, it is the perfection of the
source modulo `p`. -/
theorem CommRingCat.isPRadical_of_isUniversalHomeomorphism {A B : CommRingCat.{u}}
    (φ : A ⟶ B) {p : ℕ} [Fact p.Prime] (hB : (p : B) = 0)
    [IsUniversalHomeomorphism (Spec.map φ)] : IsPRadical φ.hom p := by
  -- `φ` factors through `A / p`, and `Spec (A / p) ⟶ Spec A` is a monomorphism.
  let I : Ideal A := .span {(p : A)}
  have hI : ∀ a ∈ I, φ.hom a = 0 := fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast, hB, zero_mul]
  let q : A ⟶ .of (A ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let ψ : .of (A ⧸ I) ⟶ B := CommRingCat.ofHom (Ideal.Quotient.lift I φ.hom hI)
  have hφ : q ≫ ψ = φ := CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk I φ.hom hI)
  have : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective q Ideal.Quotient.mk_surjective
  have h : IsUniversalHomeomorphism (Spec.map ψ ≫ Spec.map q) := by
    rwa [← Spec.map_comp, hφ]
  have : IsUniversalHomeomorphism (Spec.map ψ) :=
    MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism)
      (IsPullback.of_id_snd_comp_mono _ (Spec.map q)).flip h
  have hψ := IsUniversalHomeomorphism.isPRadical p ψ
    ((map_natCast (Ideal.Quotient.mk I) p).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)))
  refine ⟨fun x ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem ψ.hom p x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨n, a, hy⟩
  · -- An element of the kernel lies in every prime ideal of `A`, as `Spec φ` is surjective.
    rw [pNilradical_prime Fact.out, mem_nilradical, nilpotent_iff_mem_prime]
    intro P hP
    obtain ⟨Q, hQ⟩ := (Spec.map φ).surjective ⟨P, hP⟩
    have hP' : P = Q.asIdeal.comap φ.hom := congrArg PrimeSpectrum.asIdeal hQ.symm
    rw [hP', Ideal.mem_comap, RingHom.mem_ker.1 ha]
    exact zero_mem _

/-- The map induced by a universal homeomorphism on the sections over an affine open has a universal
homeomorphism as its spectrum. -/
theorem AlgebraicGeometry.IsAffineOpen.isUniversalHomeomorphism_specMap_app
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsUniversalHomeomorphism f] {U : Y.Opens}
    (hU : IsAffineOpen U) :
    IsUniversalHomeomorphism (Spec.map (f.app U)) := by
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have h : Spec.map (f.app U) = hV.isoSpec.inv ≫ f ∣_ U ≫ hU.isoSpec.hom := by
    rw [← cancel_mono hU.fromSpec, ← Scheme.Hom.appLE_eq_app,
      IsAffineOpen.SpecMap_appLE_fromSpec f hU hV]
    simp [IsAffineOpen.isoSpec_inv_ι_assoc]
  have : IsUniversalHomeomorphism (f ∣_ U) :=
    IsZariskiLocalAtTarget.restrict (P := @IsUniversalHomeomorphism) ‹_› _
  rw [h]
  infer_instance
