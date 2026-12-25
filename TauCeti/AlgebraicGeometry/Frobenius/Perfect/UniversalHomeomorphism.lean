/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
import TauCeti.RingTheory.Perfect.UniversalHomeomorphism

/-!
# Universal homeomorphisms of perfect schemes are isomorphisms

Let `p` be a prime. A universal homeomorphism `f : X ⟶ Y` of schemes over `𝔽_p` is in general far
from an isomorphism: the absolute Frobenius of the affine line and the inclusion
`Spec k ⟶ Spec k[ε]/(ε²)` are examples. This file proves that it is an isomorphism as soon as `Y`
is perfect and `X` is reduced, and in particular when both `X` and `Y` are perfect
(Bhatt–Scholze 2017, Lemma 3.8). No quasi-compactness or finiteness assumption is made.
Equivalently, the perfection carries universal homeomorphisms of schemes over `𝔽_p` to
isomorphisms, and it carries no other morphism to an isomorphism.

A universal homeomorphism is integral, hence affine, so the statement reduces to a ring map
`φ : A → B` with `A` perfect, `B` reduced and `Spec B ⟶ Spec A` a universal homeomorphism. That
`φ` is bijective is a theorem on rings, `PerfectRing.bijective_of_isIntegral_of_injective_comp`:
universal homeomorphisms of affine schemes are described by integrality, ring maps to fields and
surjectivity on prime spectra (`IsUniversalHomeomorphism.SpecMap_iff`).

Neither hypothesis can be dropped. The Checks at the end of the file treat the two morphisms
between `Spec 𝔽_p` and the dual numbers `Spec 𝔽_p[ε]/(ε²)`: the inclusion of the reduction has a
perfect source and a target that is not perfect, and the structure morphism has a perfect target
and a source that is not reduced. The perfection `Spec 𝔽_p[t^{1/p^∞}] ⟶ 𝔸¹_{𝔽_p}` of the affine
line, checked in `TauCeti.AlgebraicGeometry.Frobenius.Perfection`, is a universal homeomorphism
from a perfect scheme to a reduced one which is not an isomorphism, so the target has to be
perfect and not only reduced.

## Main results

* `TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.bijective_of_perfectRing`: a ring map from a
  perfect ring of characteristic `p` to a reduced ring whose spectrum is a universal homeomorphism
  is bijective.
* `AlgebraicGeometry.Scheme.IsPerfect.isIso_of_isUniversalHomeomorphism_of_isReduced`: a universal
  homeomorphism from a reduced scheme to a perfect scheme is an isomorphism.
* `AlgebraicGeometry.Scheme.IsPerfect.isIso_of_isUniversalHomeomorphism`: **a universal
  homeomorphism of perfect schemes is an isomorphism** (Bhatt–Scholze 2017, Lemma 3.8).
* `AlgebraicGeometry.Scheme.IsPerfect.isIso_iff_isUniversalHomeomorphism`: a morphism of perfect
  schemes is an isomorphism exactly when it is a universal homeomorphism.
* `AlgebraicGeometry.Scheme.Hom.isIso_perfection_of_isUniversalHomeomorphism` and
  `AlgebraicGeometry.Scheme.Hom.isIso_perfection_iff`: the perfection of a morphism `f` of schemes
  over `𝔽_p` is an isomorphism exactly when `f` is a universal homeomorphism.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.8.
* The Stacks Project, [Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), universal
  homeomorphisms of affine schemes in characteristic `p`.
* The Stacks Project, [Tag 01S4](https://stacks.math.columbia.edu/tag/01S4), the field-valued
  criterion for universal injectivity.
-/

public section

open CategoryTheory

universe u

/-! ### Universal homeomorphisms onto the spectrum of a perfect ring -/

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {A B : CommRingCat.{u}} (φ : A ⟶ B) (p : ℕ) [Fact p.Prime]

/-- **A universal homeomorphism onto the spectrum of a perfect ring is an isomorphism.** If `A` is
a perfect ring in which `p = 0`, `B` is reduced, and `Spec.map φ : Spec B ⟶ Spec A` is a universal
homeomorphism, then `φ : A ⟶ B` is bijective. No finiteness assumption is made on `φ`. -/
theorem IsUniversalHomeomorphism.bijective_of_perfectRing [PerfectRing A p] (hA : (p : A) = 0)
    [IsReduced B] [IsUniversalHomeomorphism (Spec.map φ)] : Function.Bijective φ.hom := by
  obtain ⟨hint, hinj, hsurj⟩ := (IsUniversalHomeomorphism.SpecMap_iff φ).1 ‹_›
  exact PerfectRing.bijective_of_isIntegral_of_injective_comp φ.hom p hA hint hinj hsurj

end TauCeti.AlgebraicGeometry

/-! ### Universal homeomorphisms of perfect schemes -/

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry MorphismProperty

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]

namespace IsPerfect

/-- **A universal homeomorphism from a reduced scheme to a perfect scheme is an isomorphism.** No
quasi-compactness assumption is made: a universal homeomorphism is affine, so the statement is
checked over the affine opens of the target, where it is
`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.bijective_of_perfectRing`. -/
theorem isIso_of_isUniversalHomeomorphism_of_isReduced [IsUniversalHomeomorphism f]
    [IsPerfect Y p] [IsReduced X] : IsIso f := by
  rw [← isomorphisms.iff, IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := isomorphisms Scheme)
    (f := f) _ (iSup_affineOpens_eq_top Y)]
  intro U
  have : IsAffine (U : Y.Opens) := U.property
  have : IsAffine (f ⁻¹ᵁ (U : Y.Opens)) := U.property.preimage f
  have hU : IsUniversalHomeomorphism (f ∣_ (U : Y.Opens)) :=
    IsZariskiLocalAtTarget.restrict ‹_› _
  have : IsUniversalHomeomorphism (Spec.map (f ∣_ (U : Y.Opens)).appTop) :=
    (arrow_mk_iso_iff @IsUniversalHomeomorphism (arrowIsoSpecΓOfIsAffine _)).1 hU
  rw [arrow_mk_iso_iff (isomorphisms _) (arrowIsoSpecΓOfIsAffine (f ∣_ (U : Y.Opens))),
    isomorphisms.iff, isIso_SpecMap_iff]
  exact IsUniversalHomeomorphism.bijective_of_perfectRing _ p
    (IsPerfect.natCast_eq_zero (X := (U : Y.Opens).toScheme) (p := p))

/-- **A universal homeomorphism of perfect schemes is an isomorphism** (Bhatt–Scholze 2017,
Lemma 3.8). The schemes are not assumed quasi-compact or quasi-separated. -/
theorem isIso_of_isUniversalHomeomorphism [IsUniversalHomeomorphism f] [IsPerfect X p]
    [IsPerfect Y p] : IsIso f :=
  have := IsPerfect.isReduced (X := X) p
  isIso_of_isUniversalHomeomorphism_of_isReduced f p

/-- A morphism of perfect schemes is an isomorphism exactly when it is a universal
homeomorphism. -/
theorem isIso_iff_isUniversalHomeomorphism [IsPerfect X p] [IsPerfect Y p] :
    IsIso f ↔ IsUniversalHomeomorphism f :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_isUniversalHomeomorphism f p⟩

end IsPerfect

namespace Hom

variable (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)

/-- **The perfection carries universal homeomorphisms to isomorphisms**: if `f : X ⟶ Y` is a
universal homeomorphism of schemes over `𝔽_p`, then `f^perf : X^perf ⟶ Y^perf` is an
isomorphism. -/
instance isIso_perfection_of_isUniversalHomeomorphism [IsUniversalHomeomorphism f] :
    IsIso (f.perfection p hX hY) :=
  IsPerfect.isIso_of_isUniversalHomeomorphism _ p

/-- The perfection of a morphism `f` of schemes over `𝔽_p` is an isomorphism exactly when `f` is a
universal homeomorphism. -/
@[simp]
theorem isIso_perfection_iff :
    IsIso (f.perfection p hX hY) ↔ IsUniversalHomeomorphism f :=
  ⟨fun _ ↦ (f.isUniversalHomeomorphism_perfection_iff p hX hY).1 inferInstance,
    fun _ ↦ inferInstance⟩

end Hom

end AlgebraicGeometry.Scheme

/-! ### Checks -/

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry Polynomial Limits

variable {p : ℕ} [hp : Fact p.Prime]

/-- The perfection of the absolute Frobenius, and of every iterate, is an isomorphism. -/
example (X : Scheme.{u}) (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    IsIso ((X.iterateFrobenius p hX n).perfection p hX hX) :=
  inferInstance

/-- The perfection of the relative Frobenius `F_{X/S} : X ⟶ X^{(p)}` is an isomorphism. -/
example {X S : Scheme.{u}} (π : X ⟶ S) (hS : (p : Γ(S, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0)
    (hX' : (p : Γ(pullback π (S.frobenius p hS), ⊤)) = 0) :
    IsIso ((π.relativeFrobenius p hS).perfection p hX hX') :=
  inferInstance

/-- The absolute Frobenius of the affine line `𝔸¹_{𝔽_p}` is a universal homeomorphism and not an
isomorphism, but its perfection is an isomorphism. -/
example :
    have hX : (p : Γ(Spec (.of (ZMod p)[X]), ⊤)) = 0 := by
      rw [← map_natCast (ΓSpecIso (.of (ZMod p)[X])).inv.hom, CharP.cast_eq_zero, map_zero]
    IsUniversalHomeomorphism ((Spec (.of (ZMod p)[X])).frobenius p hX) ∧
      ¬ IsIso ((Spec (.of (ZMod p)[X])).frobenius p hX) ∧
      IsIso (((Spec (.of (ZMod p)[X])).frobenius p hX).perfection p hX hX) :=
  ⟨inferInstance, fun h ↦ not_isPerfect_Spec_polynomial (p := p) (ZMod p)
    ((isPerfect_iff_isIso _).2 h), inferInstance⟩

/-- The relative Frobenius `F : 𝔸¹_k ⟶ (𝔸¹_k)^{(p)}` of the affine line over a perfect field `k`
of characteristic `p` is a universal homeomorphism and not an isomorphism, but its perfection is
an isomorphism. It is not an isomorphism because the Frobenius of `k` is one, so that the
projection `(𝔸¹_k)^{(p)} ⟶ 𝔸¹_k` is one, whereas their composite, the absolute Frobenius of
`𝔸¹_k`, is not. -/
example (k : Type u) [Field k] [CharP k p] [PerfectRing k p] :
    have hk : (p : Γ(Spec (.of k), ⊤)) = 0 := by
      rw [← map_natCast (ΓSpecIso (.of k)).inv.hom, CharP.cast_eq_zero, map_zero]
    let π : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom C)
    IsUniversalHomeomorphism (π.relativeFrobenius p hk) ∧
      ¬ IsIso (π.relativeFrobenius p hk) ∧
      IsIso ((π.relativeFrobenius p hk).perfection p (natCast_eq_zero_of_hom π hk)
        (natCast_eq_zero_of_hom (pullback.snd _ _) hk)) := by
  intro hk π
  refine ⟨inferInstance, fun h ↦ not_isPerfect_Spec_polynomial (p := p) k
    ((isPerfect_iff_isIso (natCast_eq_zero_of_hom π hk)).2 ?_), inferInstance⟩
  rw [← π.relativeFrobenius_fst p hk]
  infer_instance

/-- The inclusion `Spec 𝔽_p ⟶ Spec 𝔽_p[ε]/(ε²)` of the reduction of the dual numbers is a universal
homeomorphism with perfect source that is not an isomorphism: the target of a universal
homeomorphism from a perfect scheme need not be perfect. -/
example : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)).toRingHom)) ∧
    IsPerfect (Spec (.of (ZMod p))) p ∧
    ¬ IsIso (Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)).toRingHom)) := by
  set φ : CommRingCat.of (TrivSqZeroExt (ZMod p) (ZMod p)) ⟶ CommRingCat.of (ZMod p) :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)).toRingHom
  -- The kernel of `φ` squares to zero, so `φ` is `p`-radical.
  have hε (y : TrivSqZeroExt (ZMod p) (ZMod p)) (hy : y.fst = 0) : y ^ p = 0 := by
    refine pow_eq_zero_of_le hp.out.two_le ?_
    ext <;> simp [pow_two, hy]
  have : IsPRadical φ.hom p :=
    ⟨fun x ↦ ⟨0, TrivSqZeroExt.inl x, by simp [φ]⟩,
      fun y hy ↦ mem_pNilradical.2 ⟨1, by simpa using hε y hy⟩⟩
  refine ⟨IsUniversalHomeomorphism.SpecMap_of_isPRadical φ p (CharP.cast_eq_zero _ p),
    inferInstance, fun h ↦ ?_⟩
  -- An isomorphism would make `φ` injective, but `φ ε = 0`.
  have := (isIso_SpecMap_iff.1 h).1 (a₁ := TrivSqZeroExt.inr 1) (a₂ := 0) (by simp [φ])
  simpa using congrArg TrivSqZeroExt.snd this

/-- The structure morphism `Spec 𝔽_p[ε]/(ε²) ⟶ Spec 𝔽_p` of the dual numbers is a universal
homeomorphism with perfect target and non-reduced source that is not an isomorphism: the source
of a universal homeomorphism to a perfect scheme has to be reduced. -/
example : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.inlHom (ZMod p) (ZMod p)))) ∧
    IsPerfect (Spec (.of (ZMod p))) p ∧
    ¬ IsReduced (Spec (.of (TrivSqZeroExt (ZMod p) (ZMod p)))) ∧
    ¬ IsIso (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom (ZMod p) (ZMod p)))) := by
  set φ : CommRingCat.of (ZMod p) ⟶ CommRingCat.of (TrivSqZeroExt (ZMod p) (ZMod p)) :=
    CommRingCat.ofHom (TrivSqZeroExt.inlHom (ZMod p) (ZMod p))
  have : CharP (TrivSqZeroExt (ZMod p) (ZMod p)) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom _ _) TrivSqZeroExt.inl_injective p
  -- Every dual number `y` differs from the constant `y.fst` by a multiple of `ε`.
  have hε (y : TrivSqZeroExt (ZMod p) (ZMod p)) : y ^ p = TrivSqZeroExt.inl (y.fst ^ p) := by
    have h : (y - TrivSqZeroExt.inl y.fst) ^ p = 0 := by
      refine pow_eq_zero_of_le hp.out.two_le ?_
      ext <;> simp [pow_two]
    rwa [sub_pow_char, sub_eq_zero, TrivSqZeroExt.inl_pow] at h
  have : IsPRadical φ.hom p :=
    ⟨fun y ↦ ⟨1, y.fst ^ p, by simp [φ, hε y]⟩, fun x hx ↦ by
      have : x = 0 := by simpa [φ] using congrArg TrivSqZeroExt.fst hx
      simp [this]⟩
  refine ⟨IsUniversalHomeomorphism.SpecMap_of_isPRadical φ p (CharP.cast_eq_zero _ p),
    inferInstance, fun h ↦ ?_, fun h ↦ ?_⟩
  -- The dual numbers are not reduced, as `ε ^ 2 = 0`.
  · have := (affine_isReduced_iff (.of (TrivSqZeroExt (ZMod p) (ZMod p)))).1 h
    have hε0 : (TrivSqZeroExt.inr 1 : TrivSqZeroExt (ZMod p) (ZMod p)) = 0 :=
      IsNilpotent.eq_zero ⟨2, by ext <;> simp [pow_two]⟩
    simpa using congrArg TrivSqZeroExt.snd hε0
  -- An isomorphism would make `φ` surjective, but `ε` is not a constant.
  obtain ⟨x, hx⟩ := (isIso_SpecMap_iff.1 h).2 (TrivSqZeroExt.inr 1)
  simpa [φ] using congrArg TrivSqZeroExt.snd hx

end AlgebraicGeometry.Scheme
