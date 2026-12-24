/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Pair
import TauCeti.Algebra.Category.Ring.Pullback
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.ClosedPair
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Affine
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.IsoInvariance
import TauCeti.RingTheory.Perfect.Colimit.MilnorSquare

/-!
# Effective descent on the perfection along pairs of closed subschemes

Let `p` be a prime and let `C_p` be the category of quasi-compact quasi-separated schemes over
`𝔽_p` (`AlgebraicGeometry.QCQSCharPScheme`). This file proves that the pseudofunctor
`U ↦ Vect(U^perf)` of finite locally free modules on the perfection has effective descent for a
pair of closed subschemes `Spec (R ⧸ J₁)` and `Spec (R ⧸ J₂)` which cover an affine scheme
`Spec R` of `C_p`, that is, for ideals such that `J₁ * J₂` consists of nilpotent elements
(`AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_quotientMk`).
In the proof that `U ↦ Vect(U^perf)` is a stack for the v-topology, this is what reduces descent
over a ring with zero divisors to descent over proper quotients.

The two ideals may coincide: for `J₁ = J₂ = J` with `J ^ 2 = 0` both legs are the nilimmersion
`Spec (R ⧸ J) ⟶ Spec R`. For `Vect(U)` in place of `Vect(U^perf)` the statement fails in general,
for instance for this nilimmersion, as the square

```
  R ──────▶ R ⧸ J₁
  │           │
  ▼           ▼
  R ⧸ J₂ ─▶ R ⧸ (J₁ ⊔ J₂)
```

is a fibre product only if `J₁ ⊓ J₂ = 0`. The square of colimit perfections always is one
(`TauCeti.ColimitPerfection.bijective_pullbackLift_map`), and its maps are surjective, so Milnor
patching applies to it in the form of
`TauCeti.AlgebraicGeometry.Descent.vectPseudofunctor_isStackFor_pairArrows_specMap`. The spectra
of the colimit perfections are the perfections of the spectra
(`AlgebraicGeometry.Scheme.specColimitPerfectionIsoPerfection`), and descent for
`U ↦ Vect(U^perf)` along the pair is descent for `Vect` along the perfected pair.

## Main results

* `isStackFor_perfection_comp_vectPseudofunctor_pairArrows_specMap`, in the namespace
  `AlgebraicGeometry.QCQSCharPScheme`: effective descent for the pair of closed
  immersions given by two surjective homomorphisms `g₁ : R ⟶ B₁`, `g₂ : R ⟶ B₂` with
  `ker g₁ * ker g₂ ≤ nilradical R`.
* `AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_quotientMk`:
  the case of the quotients by two ideals.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2.
-/

public section

universe u

open CategoryTheory Limits WalkingPair TauCeti TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ} [Fact p.Prime]

/-- A commutative square of commutative rings whose comparison map to the fibre product is
bijective is a pullback square in `CommRingCat`. -/
private lemma isPullback_of_bijective_pullbackLift {A B C D : CommRingCat.{u}} {f : A ⟶ B}
    {g : A ⟶ C} {q : B ⟶ D} {r : C ⟶ D} (w : q.hom.comp f.hom = r.hom.comp g.hom)
    (h : Function.Bijective (q.hom.pullbackLift r.hom f.hom g.hom w)) : IsPullback f g q r :=
  (RingHom.isPullback_pullback q.hom r.hom).of_iso' (RingEquiv.ofBijective _ h).toCommRingCatIso
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (CommRingCat.hom_ext (RingHom.pullbackFst_comp_pullbackLift _ _ w))
    (CommRingCat.hom_ext (RingHom.pullbackSnd_comp_pullbackLift _ _ w)) (by simp) (by simp)

/-- A quotient map `R → R ⧸ I` factors as a surjection through every quotient of `R` by a smaller
ideal. -/
private lemma exists_surjective_comp_eq_quotientMk {R B : Type u} [CommRing R] [CommRing B]
    {g : R →+* B} (hg : Function.Surjective g) {I : Ideal R} (hI : RingHom.ker g ≤ I) :
    ∃ q : B →+* R ⧸ I, Function.Surjective q ∧ q.comp g = Ideal.Quotient.mk I := by
  have hq := RingHom.liftOfSurjective_comp g hg ⟨Ideal.Quotient.mk I, by rwa [Ideal.mk_ker]⟩
  refine ⟨_, fun y ↦ ?_, hq⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨g r, RingHom.congr_fun hq r⟩

/-- The square of colimit perfections of `R`, of two quotients `B₁` and `B₂` of `R` such that the
product of the two kernels consists of nilpotent elements, and of the quotient of `R` by the sum of
the kernels, is a pullback square with surjective maps. -/
private lemma exists_isPullback_colimitPerfection_map {R B₁ B₂ : CommRingCat.{u}} (g₁ : R ⟶ B₁)
    (g₂ : R ⟶ B₂) (hR : (p : R) = 0) (h₁ : (p : B₁) = 0) (h₂ : (p : B₂) = 0)
    (hg₁ : Function.Surjective g₁) (hg₂ : Function.Surjective g₂)
    (h : RingHom.ker g₁.hom * RingHom.ker g₂.hom ≤ nilradical R) :
    ∃ (Q : CommRingCat.{u}) (q₁ : CommRingCat.of (ColimitPerfection B₁ p h₁) ⟶ Q)
      (q₂ : CommRingCat.of (ColimitPerfection B₂ p h₂) ⟶ Q),
      Function.Surjective q₁ ∧ Function.Surjective q₂ ∧
        IsPullback (CommRingCat.ofHom (ColimitPerfection.map hR h₁ g₁.hom))
          (CommRingCat.ofHom (ColimitPerfection.map hR h₂ g₂.hom)) q₁ q₂ := by
  let I := RingHom.ker g₁.hom ⊔ RingHom.ker g₂.hom
  have hI : (p : R ⧸ I) = 0 := by simpa using congrArg (Ideal.Quotient.mk I) hR
  obtain ⟨q₁, hq₁, hc₁⟩ := exists_surjective_comp_eq_quotientMk hg₁ (le_sup_left : _ ≤ I)
  obtain ⟨q₂, hq₂, hc₂⟩ := exists_surjective_comp_eq_quotientMk hg₂ (le_sup_right : _ ≤ I)
  exact ⟨.of (ColimitPerfection (R ⧸ I) p hI), CommRingCat.ofHom (ColimitPerfection.map h₁ hI q₁),
    CommRingCat.ofHom (ColimitPerfection.map h₂ hI q₂), ColimitPerfection.map_surjective h₁ hI hq₁,
    ColimitPerfection.map_surjective h₂ hI hq₂, isPullback_of_bijective_pullbackLift _
      (ColimitPerfection.bijective_pullbackLift_map (hc₁.trans hc₂.symm) hg₁ hg₂ h
        (by rw [hc₁, Ideal.mk_ker]))⟩

/-- **Effective descent on the perfection for a pair of closed subschemes.** Let `g₁ : R ⟶ B₁` and
`g₂ : R ⟶ B₂` be surjective homomorphisms of rings in which `p` vanishes, such that the product of
their kernels consists of nilpotent elements: `Spec R` is the union of its closed subschemes
`Spec B₁` and `Spec B₂` as a topological space. The pseudofunctor `U ↦ Vect(U^perf)` has effective
descent for the pair `{Spec B₁ ⟶ Spec R, Spec B₂ ⟶ Spec R}`. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_pairArrows_specMap
    {R B₁ B₂ : CommRingCat.{u}} (g₁ : R ⟶ B₁) (g₂ : R ⟶ B₂) (hR : (p : R) = 0)
    (h₁ : (p : B₁) = 0) (h₂ : (p : B₂) = 0)
    (hg₁ : Function.Surjective g₁) (hg₂ : Function.Surjective g₂)
    (h : RingHom.ker g₁.hom * RingHom.ker g₂.hom ≤ nilradical R) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (.ofArrows _ (pairArrows (specMap g₁ hR h₁) (specMap g₂ hR h₂))) := by
  obtain ⟨Q, q₁, q₂, hq₁, hq₂, H⟩ :=
    exists_isPullback_colimitPerfection_map g₁ g₂ hR h₁ h₂ hg₁ hg₂ h
  rw [Pseudofunctor.isStackFor_toPseudofunctor_comp_ofArrows_iff]
  refine (Pseudofunctor.isStackFor_ofArrows_iff_of_iso _
    (Scheme.specColimitPerfectionIsoPerfection R hR) (fun
      | left => Scheme.specColimitPerfectionIsoPerfection B₁ h₁
      | right => Scheme.specColimitPerfectionIsoPerfection B₂ h₂) ?_).2
    (vectPseudofunctor_isStackFor_pairArrows_specMap H hq₁ hq₂)
  rintro (_ | _)
  · exact (Scheme.specColimitPerfectionIsoPerfection_hom_naturality g₁ hR h₁).symm
  · exact (Scheme.specColimitPerfectionIsoPerfection_hom_naturality g₂ hR h₂).symm

/-- **Effective descent on the perfection for two closed subschemes of an affine scheme.** Let `R`
be a ring in which `p` vanishes and let `J₁` and `J₂` be ideals of `R`, possibly equal, whose
product consists of nilpotent elements. The pseudofunctor `U ↦ Vect(U^perf)` has effective descent
for the pair `{Spec (R ⧸ J₁) ⟶ Spec R, Spec (R ⧸ J₂) ⟶ Spec R}`. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_quotientMk {R : Type u} [CommRing R]
    {J₁ J₂ : Ideal R} (hR : (p : R) = 0) (h₁ : (p : R ⧸ J₁) = 0) (h₂ : (p : R ⧸ J₂) = 0)
    (h : J₁ * J₂ ≤ nilradical R) :
    ((perfection.{u} p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (.ofArrows _ (pairArrows (specMap (CommRingCat.ofHom (Ideal.Quotient.mk J₁)) hR h₁)
        (specMap (CommRingCat.ofHom (Ideal.Quotient.mk J₂)) hR h₂))) :=
  isStackFor_perfection_comp_vectPseudofunctor_pairArrows_specMap _ _ hR h₁ h₂
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective (by simpa using h)

end AlgebraicGeometry.QCQSCharPScheme
