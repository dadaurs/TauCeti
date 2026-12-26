/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Frobenius.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Universal homeomorphisms in characteristic `p` on sections over affine opens

Let `f : X ⟶ Y` be a universal homeomorphism, and suppose that the prime `p` vanishes on `X`. For an
affine open `U` of `Y` the map `Γ(Y, U) → Γ(X, f⁻¹ U)` is `p`-radical: every function on `f⁻¹ U` has
a `p ^ n`-th power which comes from `U`, and the kernel consists of nilpotent functions. In
particular this holds for the structure morphism `X^perf ⟶ X` of the perfection.

For affine schemes this says that a ring map `φ : A ⟶ B` with `p = 0` in `B`, such that
`Spec B ⟶ Spec A` is a universal homeomorphism, is `p`-radical. When `p = 0` in `A` as well, this is
`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isPRadical`, to which the general case reduces.
The converse, for every `B` with `p = 0`, is
`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.SpecMap_of_isPRadical`.

## Main results

* `CommRingCat.isPRadical_of_isUniversalHomeomorphism`: ring maps to rings in which `p = 0` whose
  spectrum is a universal homeomorphism are `p`-radical.
* `AlgebraicGeometry.IsAffineOpen.isPRadical_app`: the map on sections over an affine open is
  `p`-radical.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Section 3.
* The Stacks Project, [Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), universal
  homeomorphisms in characteristic `p`.
-/

public section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-- **A map to a ring in which `p = 0` whose spectrum is a universal homeomorphism is
`p`-radical.** This is `TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isPRadical` without the
assumption that `p` vanishes in the source. If the target is perfect, it is the perfection of the
source modulo `p`. -/
theorem _root_.CommRingCat.isPRadical_of_isUniversalHomeomorphism {A B : CommRingCat.{u}}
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
theorem IsAffineOpen.isUniversalHomeomorphism_specMap_app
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

/-- Let `f : X ⟶ Y` be a universal homeomorphism, for example the structure morphism of the
perfection, and suppose that the prime `p` vanishes on `X`. Then the map on sections over an affine
open of `Y` is `p`-radical. -/
theorem IsAffineOpen.isPRadical_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsUniversalHomeomorphism f]
    {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {U : Y.Opens} (hU : IsAffineOpen U) :
    IsPRadical (f.app U).hom p :=
  have := hU.isUniversalHomeomorphism_specMap_app f
  CommRingCat.isPRadical_of_isUniversalHomeomorphism _ (Scheme.natCast_app_eq_zero hX _)

end AlgebraicGeometry
