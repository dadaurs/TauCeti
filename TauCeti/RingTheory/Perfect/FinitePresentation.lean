/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FinitePresentation
public import TauCeti.RingTheory.Perfect.Colimit.IsPRadical

/-!
# Perfectly finitely presented ring maps

Let `p` be a prime. A map `g : B →+* A` of perfect rings in which `p` vanishes is *perfectly
finitely presented* if `A` is the perfection of a finitely presented `B`-algebra `A₀`
(Bhatt–Scholze 2017, Definition 3.10). For instance the perfection of a polynomial ring in finitely
many variables over a perfect ring `B` is perfectly finitely presented over `B`, although it is
usually not finitely generated.

The perfection of `A₀` is the unique perfect ring with a `p`-radical map from `A₀`, so we define
`RingHom.PerfectlyFinitePresentation g p` by the existence of a factorization of `g` into a finitely
presented map and a `p`-radical one. This form makes no reference to a construction of the
perfection, and it is the affine case of the geometric description of a perfectly finitely
presented morphism as a universal homeomorphism followed by a finitely presented morphism.

## Main definitions

* `RingHom.PerfectlyFinitePresentation g p`: `g` is perfectly finitely presented.

## Main results

* `RingHom.perfectlyFinitePresentation_iff_exists_colimitPerfection`: for a perfect ring `A` in
  which `p = 0`, the map `g : B →+* A` is perfectly finitely presented exactly when `A` is
  isomorphic over `B` to the colimit perfection of a finitely presented `B`-algebra.
* `RingHom.FinitePresentation.perfectlyFinitePresentation`: finitely presented ring maps are
  perfectly finitely presented.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.10.
-/

public section

universe u v w

namespace RingHom

variable {B : Type u} {A : Type v} [CommRing B] [CommRing A] {g : B →+* A} {p : ℕ}

/-- A ring map `g : B →+* A` is *perfectly finitely presented* if it factors as a finitely
presented map `B →+* A₀` followed by a `p`-radical map `A₀ →+* A`. The notion is meant for perfect
rings `A` and `B` in which the prime `p` vanishes; then `A` is the colimit perfection of `A₀`
(`RingHom.perfectlyFinitePresentation_iff_exists_colimitPerfection`), and `A₀` is called a *model*
of `A`. Bhatt–Scholze 2017, Definition 3.10. -/
def PerfectlyFinitePresentation (g : B →+* A) (p : ℕ) : Prop :=
  ∃ (A₀ : Type u) (_ : CommRing A₀) (g₀ : B →+* A₀) (φ : A₀ →+* A),
    g₀.FinitePresentation ∧ IsPRadical φ p ∧ φ.comp g₀ = g

/-- The definition of a perfectly finitely presented ring map: a finitely presented map followed by
a `p`-radical one. -/
theorem perfectlyFinitePresentation_iff_exists_isPRadical :
    g.PerfectlyFinitePresentation p ↔
      ∃ (A₀ : Type u) (_ : CommRing A₀) (g₀ : B →+* A₀) (φ : A₀ →+* A),
        g₀.FinitePresentation ∧ IsPRadical φ p ∧ φ.comp g₀ = g :=
  .rfl

namespace PerfectlyFinitePresentation

/-- A finitely presented map `B →+* A₀` followed by a `p`-radical map is perfectly finitely
presented. The ring `A₀` may live in any universe. -/
theorem of_isPRadical {A₀ : Type w} [CommRing A₀] {g₀ : B →+* A₀} (hg₀ : g₀.FinitePresentation)
    (φ : A₀ →+* A) [hφ : IsPRadical φ p] : (φ.comp g₀).PerfectlyFinitePresentation p := by
  let := g₀.toAlgebra
  have : Algebra.FinitePresentation B A₀ := hg₀
  obtain ⟨n, I, e, hI⟩ := Algebra.FinitePresentation.iff.mp this
  have : IsPRadical (e : (MvPolynomial (Fin n) B ⧸ I) →+* A₀) p :=
    .of_ringEquiv e.toRingEquiv
  refine ⟨_, inferInstance, algebraMap B (MvPolynomial (Fin n) B ⧸ I),
    φ.comp (e : (MvPolynomial (Fin n) B ⧸ I) →+* A₀),
    finitePresentation_algebraMap.mpr (.quotient hI), .trans _ _ p, ?_⟩
  rw [RingHom.comp_assoc]
  exact congrArg φ.comp e.toAlgHom.comp_algebraMap

/-- A perfectly finitely presented map followed by a `p`-radical map is perfectly finitely
presented. -/
theorem comp_isPRadical {C : Type w} [CommRing C] (hg : g.PerfectlyFinitePresentation p)
    (φ : A →+* C) [IsPRadical φ p] : (φ.comp g).PerfectlyFinitePresentation p := by
  obtain ⟨A₀, _, g₀, ψ, hg₀, _, rfl⟩ := hg
  exact ⟨A₀, _, g₀, φ.comp ψ, hg₀, .trans _ _ p, rfl⟩

/-- A finitely presented map followed by a perfectly finitely presented map is perfectly finitely
presented. -/
theorem comp_finitePresentation {C : Type w} [CommRing C] (hg : g.PerfectlyFinitePresentation p)
    {h : C →+* B} (hh : h.FinitePresentation) : (g.comp h).PerfectlyFinitePresentation p := by
  obtain ⟨A₀, _, g₀, φ, hg₀, _, rfl⟩ := hg
  exact of_isPRadical (hg₀.comp hh) φ

/-- A finitely presented ring map is perfectly finitely presented. -/
theorem _root_.RingHom.FinitePresentation.perfectlyFinitePresentation (hg : g.FinitePresentation) :
    g.PerfectlyFinitePresentation p :=
  of_isPRadical hg (RingHom.id A)

end PerfectlyFinitePresentation

/-- **A map to a perfect ring is perfectly finitely presented exactly when the target is the
perfection of a finitely presented algebra.** The prime `p` need not vanish in the source `B`.
Bhatt–Scholze 2017, Definition 3.10. -/
theorem perfectlyFinitePresentation_iff_exists_colimitPerfection [Fact p.Prime]
    [PerfectRing A p] (hA : (p : A) = 0) :
    g.PerfectlyFinitePresentation p ↔ ∃
      (A₀ : Type u) (_ : CommRing A₀) (hA₀ : (p : A₀) = 0)
      (g₀ : B →+* A₀) (e : TauCeti.ColimitPerfection A₀ p hA₀ ≃+* A),
      g₀.FinitePresentation ∧
        (e : _ →+* A).comp ((TauCeti.ColimitPerfection.of A₀ p hA₀).comp g₀) = g := by
  constructor
  · rintro ⟨A₀, _, g₀, φ, hg₀, _, rfl⟩
    -- The map `φ` factors through a `p`-radical map from the finitely presented algebra `A₀ / p`.
    let I : Ideal A₀ := .span {(p : A₀)}
    have hI : (p : A₀ ⧸ I) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (p : A₀))
    let ψ : A₀ ⧸ I →+* A := Ideal.Quotient.lift I φ fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul, map_natCast, hA, zero_mul]
    have hψ : ψ.comp (Ideal.Quotient.mk I) = φ := Ideal.Quotient.lift_comp_mk I φ _
    have : IsPRadical ψ p := by
      refine ⟨fun x ↦ ?_, fun a ha ↦ ?_⟩
      · obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem φ p x
        exact ⟨n, Ideal.Quotient.mk I y, hy⟩
      · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨n, hn⟩ := mem_pNilradical.1 (IsPRadical.ker_le φ p ha)
        exact mem_pNilradical.2 ⟨n, by rw [← map_pow, hn, map_zero]⟩
    have hmk : (Ideal.Quotient.mk I).FinitePresentation :=
      .of_surjective _ Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]
        exact Submodule.fg_span_singleton _)
    exact ⟨_, inferInstance, hI, (Ideal.Quotient.mk I).comp g₀,
      TauCeti.ColimitPerfection.equivOfIsPRadical ψ hI, hmk.comp hg₀, by
        rw [← RingHom.comp_assoc, TauCeti.ColimitPerfection.equivOfIsPRadical_comp_of,
          ← RingHom.comp_assoc, hψ]⟩
  · rintro ⟨A₀, _, hA₀, g₀, e, hg₀, rfl⟩
    let e' : TauCeti.ColimitPerfection A₀ p hA₀ →+* A := e
    have : IsPRadical e' p := .of_ringEquiv e
    have : IsPRadical (e'.comp (TauCeti.ColimitPerfection.of A₀ p hA₀)) p := .trans _ _ p
    exact .of_isPRadical hg₀ (e'.comp (TauCeti.ColimitPerfection.of A₀ p hA₀))

end RingHom
