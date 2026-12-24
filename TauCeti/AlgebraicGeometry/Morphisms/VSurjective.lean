/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Stalk
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# v-surjective families of schemes

A family of morphisms of schemes `f i : X i ⟶ Y` is *v-surjective* when every morphism
`Spec V ⟶ Y` from the spectrum of a valuation domain lifts to some `X i` after an injective local
homomorphism `V →+* W` to another valuation domain. For a single morphism `Spec B ⟶ Spec A` this
is the condition `RingHom.IsVCover` on `A →+* B`. The finite v-surjective families of
quasi-compact quasi-separated schemes are the coverings of the v-topology of Bhatt–Scholze and
Rydh; no finiteness or quasi-compactness is built into the definition here. As for
`RingHom.IsVCover`, the test rings live in the universe of the schemes and their rank is
unrestricted.

A morphism `Spec V ⟶ Y` lifts in this sense exactly when the specialization from the generic to
the closed point of `Spec V` lifts to the base change of some `f i` along it
(`AlgebraicGeometry.isVSurjective_iff_exists_specializes`). Flat morphisms lift generizations and
universally closed morphisms lift specializations, so jointly surjective families of either kind
are v-surjective. A family mixing the two kinds need not be: the open immersion of the punctured
line and the closed immersion of the origin are jointly surjective on the affine line and not
v-surjective.

## Main definitions

* `AlgebraicGeometry.IsVSurjective`: the valuative lifting property of a family of morphisms
  with a common target.

## Main results

* `AlgebraicGeometry.IsVSurjective.of_comp_eq_id`, `AlgebraicGeometry.IsVSurjective.of_isIso`: a
  family with a member that has a section, in particular an isomorphism, is v-surjective.
* `AlgebraicGeometry.IsVSurjective.of_refinement`: a family refined by a v-surjective family is
  v-surjective.
* `AlgebraicGeometry.IsVSurjective.reindex`: v-surjectivity is preserved by reindexing along a
  surjection.
* `AlgebraicGeometry.IsVSurjective.comp`: v-surjective families compose.
* `AlgebraicGeometry.IsVSurjective.of_isPullback`,
  `AlgebraicGeometry.IsVSurjective.pullback_fst`, `AlgebraicGeometry.IsVSurjective.pullback_snd`:
  v-surjective families are stable under base change.
* `AlgebraicGeometry.IsVSurjective.exists_mem_range`: a v-surjective family is jointly
  surjective. Hence a property of points of `Y` can be checked on the family
  (`AlgebraicGeometry.IsVSurjective.forall_iff`), and `Y` is quasi-compact if the family is finite
  and its members are quasi-compact (`AlgebraicGeometry.IsVSurjective.compactSpace`).
* `AlgebraicGeometry.exists_valuationRing_of_specializes`: a specialization in a scheme over
  `Spec V` lying over the specialization from the generic to the closed point is dominated by the
  spectrum of a valuation domain extending `V`.
* `AlgebraicGeometry.isVSurjective_iff_exists_specializes`: the criterion by specializations.
* `AlgebraicGeometry.isVSurjective_specMap_iff`: `Spec.map φ` is v-surjective if and only if
  `φ` is a v-cover of rings, and `AlgebraicGeometry.isVSurjective_iff_isVCover_appTop` is the
  same statement for a morphism of affine schemes and its homomorphism on global sections.
* `AlgebraicGeometry.IsVSurjective.of_flat`: jointly surjective families of flat morphisms are
  v-surjective; in particular so are Zariski, étale and fpqc coverings.
* `AlgebraicGeometry.IsVSurjective.of_universallyClosed`: jointly surjective families of
  universally closed morphisms are v-surjective; in particular so are proper surjections.
* `AlgebraicGeometry.IsVSurjective.of_isClosedImmersion`: jointly surjective families of closed
  immersions are v-surjective.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1 and Remark 2.2.
* D. Rydh, *Submersions and effective descent of étale morphisms*, Bull. Soc. Math. France 138
  (2010), Definition 2.2 and Theorem 2.8.
-/

public section

universe u

open CategoryTheory Limits IsLocalRing

namespace AlgebraicGeometry

variable {ι : Type*} {Y : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ Y}

/-- Evaluating a commutative triangle of schemes at a point. Stated for use where the point of
a spectrum is written as a prime, so that rewriting with `Scheme.Hom.comp_apply` fails. -/
private theorem apply_apply_eq {X Y Z : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (h : a ≫ b = c) (x : X) : b (a x) = c x := by
  subst h
  exact (Scheme.Hom.comp_apply _ _ _).symm

/-- A family of morphisms of schemes `f i : X i ⟶ Y` is *v-surjective* if every morphism
`g : Spec V ⟶ Y` from the spectrum of a valuation domain `V` lifts to some `X i` after an
injective local homomorphism `e : V →+* W` to a valuation domain `W`: there is
`h : Spec W ⟶ X i` with `h ≫ f i = Spec.map e ≫ g`. The test rings live in the universe of the
schemes. -/
def IsVSurjective (f : ∀ i, X i ⟶ Y) : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (g : Spec (.of V) ⟶ Y),
    ∃ (i : ι) (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (e : V →+* W)
      (h : Spec (.of W) ⟶ X i), Function.Injective e ∧ IsLocalHom e ∧
        h ≫ f i = Spec.map (CommRingCat.ofHom e) ≫ g

/-- Unfolding `AlgebraicGeometry.IsVSurjective`. -/
theorem isVSurjective_iff (f : ∀ i, X i ⟶ Y) :
    IsVSurjective f ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (g : Spec (.of V) ⟶ Y),
        ∃ (i : ι) (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
          (e : V →+* W) (h : Spec (.of W) ⟶ X i), Function.Injective e ∧ IsLocalHom e ∧
            h ≫ f i = Spec.map (CommRingCat.ofHom e) ≫ g :=
  Iff.rfl

namespace IsVSurjective

/-- If every morphism from the spectrum of a valuation domain lifts to a member of the family
without enlarging the valuation ring, then the family is v-surjective. -/
theorem of_forall_exists_comp_eq
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (g : Spec (.of V) ⟶ Y),
      ∃ (i : ι) (l : Spec (.of V) ⟶ X i), l ≫ f i = g) :
    IsVSurjective f := by
  intro V _ _ _ g
  obtain ⟨i, l, hl⟩ := h V g
  refine ⟨i, V, ‹_›, ‹_›, ‹_›, RingHom.id V, l, Function.injective_id, inferInstance, ?_⟩
  rw [hl]
  exact (Category.id_comp g).symm.trans (congrArg (· ≫ g) (Spec.map_id _).symm)

/-- A family with a member that has a section is v-surjective. -/
theorem of_comp_eq_id (i : ι) (s : Y ⟶ X i) (hs : s ≫ f i = 𝟙 Y) : IsVSurjective f :=
  of_forall_exists_comp_eq fun _ _ _ _ g => ⟨i, g ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩

/-- A family with a member that is an isomorphism is v-surjective. -/
theorem of_isIso (i : ι) [IsIso (f i)] : IsVSurjective f :=
  of_comp_eq_id i (inv (f i)) (IsIso.inv_hom_id (f i))

/-- A family refined by a v-surjective family is v-surjective: if every member of a v-surjective
family `g` factors through a member of `f`, then `f` is v-surjective. -/
theorem of_refinement {κ : Type*} {Z : κ → Scheme.{u}} {g : ∀ j, Z j ⟶ Y} (hg : IsVSurjective g)
    (H : ∀ j, ∃ (i : ι) (a : Z j ⟶ X i), a ≫ f i = g j) : IsVSurjective f := by
  intro V _ _ _ p
  obtain ⟨j, W, i₁, i₂, i₃, e, h, he, he', hh⟩ := hg V p
  obtain ⟨i, a, ha⟩ := H j
  exact ⟨i, W, i₁, i₂, i₃, e, h ≫ a, he, he', by rw [Category.assoc, ha, hh]⟩

/-- A family obtained from a v-surjective family by reindexing along a surjection is
v-surjective. -/
theorem reindex {κ : Type*} {e : κ → ι} (he : Function.Surjective e) (hf : IsVSurjective f) :
    IsVSurjective fun k => f (e k) :=
  hf.of_refinement fun i => by
    obtain ⟨k, rfl⟩ := he i
    exact ⟨k, 𝟙 _, Category.id_comp _⟩

/-- v-surjective families compose: if `f i : X i ⟶ Y` is v-surjective and so is
`g i j : Z i j ⟶ X i` for every `i`, then the family of composites `Z i j ⟶ Y` is
v-surjective. -/
protected theorem comp {κ : ι → Type*} {Z : ∀ i, κ i → Scheme.{u}} {g : ∀ i j, Z i j ⟶ X i}
    (hf : IsVSurjective f) (hg : ∀ i, IsVSurjective (g i)) :
    IsVSurjective fun p : Σ i, κ i => g p.1 p.2 ≫ f p.1 := by
  intro V _ _ _ p
  obtain ⟨i, W₁, _, _, _, e₁, h₁, he₁, _, hh₁⟩ := hf V p
  obtain ⟨j, W₂, i₁, i₂, i₃, e₂, h₂, he₂, _, hh₂⟩ := hg i W₁ h₁
  refine ⟨⟨i, j⟩, W₂, i₁, i₂, i₃, e₂.comp e₁, h₂, he₂.comp he₁, inferInstance, ?_⟩
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← hh₁, ← Category.assoc h₂, hh₂,
    Category.assoc]

/-- v-surjective families are stable under base change: if every `f' i : X' i ⟶ Y'` is a base
change of `f i : X i ⟶ Y` along `p : Y' ⟶ Y` and `f` is v-surjective, then so is `f'`. -/
theorem of_isPullback {Y' : Scheme.{u}} {p : Y' ⟶ Y} {X' : ι → Scheme.{u}}
    {f' : ∀ i, X' i ⟶ Y'} {q : ∀ i, X' i ⟶ X i} (H : ∀ i, IsPullback (q i) (f' i) (f i) p)
    (hf : IsVSurjective f) : IsVSurjective f' := by
  intro V _ _ _ g
  obtain ⟨i, W, i₁, i₂, i₃, e, h, he, he', hh⟩ := hf V (g ≫ p)
  exact ⟨i, W, i₁, i₂, i₃, e, (H i).lift h (Spec.map (CommRingCat.ofHom e) ≫ g)
    (by rw [hh, Category.assoc]), he, he', (H i).lift_snd _ _ _⟩

/-- The base change of a v-surjective family along `p : Y' ⟶ Y`, in the form
`X i ×[Y] Y' ⟶ Y'`, is v-surjective. -/
theorem pullback_snd (hf : IsVSurjective f) {Y' : Scheme.{u}} (p : Y' ⟶ Y) :
    IsVSurjective fun i => pullback.snd (f i) p :=
  of_isPullback (fun i => IsPullback.of_hasPullback (f i) p) hf

/-- The base change of a v-surjective family along `p : Y' ⟶ Y`, in the form
`Y' ×[Y] X i ⟶ Y'`, is v-surjective. -/
theorem pullback_fst (hf : IsVSurjective f) {Y' : Scheme.{u}} (p : Y' ⟶ Y) :
    IsVSurjective fun i => pullback.fst p (f i) :=
  of_isPullback (fun i => (IsPullback.of_hasPullback p (f i)).flip) hf

/-- A v-surjective family is jointly surjective. -/
theorem exists_mem_range (hf : IsVSurjective f) (y : Y) : ∃ i, y ∈ Set.range (f i) := by
  obtain ⟨i, W, _, _, _, e, h, -, -, hh⟩ :=
    hf (IsLocalRing.ResidueField (Y.presheaf.stalk y)) (Y.fromSpecResidueField y)
  exact ⟨i, h (closedPoint W), (apply_apply_eq hh _).trans <|
    (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)⟩

/-- A property holds at every point of `Y` if and only if it holds at the images of the points of
the members of a v-surjective family: the members are jointly surjective. -/
protected theorem forall_iff (hf : IsVSurjective f) {P : Y → Prop} :
    (∀ y, P y) ↔ ∀ i x, P (f i x) :=
  ⟨fun h i x ↦ h _, fun h y ↦ by
    obtain ⟨i, x, rfl⟩ := hf.exists_mem_range y
    exact h i x⟩

/-- A scheme with a finite v-surjective family of quasi-compact schemes over it is quasi-compact: it
is the union of their images. -/
theorem compactSpace [Finite ι] [∀ i, CompactSpace (X i)] (hf : IsVSurjective f) :
    CompactSpace Y := by
  refine ⟨?_⟩
  rw [← Set.iUnion_eq_univ_iff.2 hf.exists_mem_range]
  exact isCompact_iUnion fun i ↦ isCompact_range (f i).continuous

end IsVSurjective

/-- Let `p : T ⟶ Spec V` be a scheme over the spectrum of a valuation domain. A specialization
`t ⤳ t'` of points of `T` lying over the generic and the closed point of `Spec V` is dominated
by a valuation domain: there are an injective local homomorphism `e : V →+* W` to a valuation
domain and a morphism `h : Spec W ⟶ T` over `Spec V`. -/
theorem exists_valuationRing_of_specializes {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] {T : Scheme.{u}} (p : T ⟶ Spec (.of V)) {t t' : T} (h : t ⤳ t')
    (ht : p t = (⊥ : PrimeSpectrum V)) (ht' : p t' = closedPoint V) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (e : V →+* W)
      (h : Spec (.of W) ⟶ T), Function.Injective e ∧ IsLocalHom e ∧
        h ≫ p = Spec.map (CommRingCat.ofHom e) := by
  -- `t` is the image of a prime `P` of the local ring at `t'`, which is a `V`-algebra
  obtain ⟨P, rfl⟩ : t ∈ Set.range (T.fromSpecStalk t') := by
    rw [Scheme.range_fromSpecStalk]
    exact h
  let φ : CommRingCat.of V ⟶ T.presheaf.stalk t' := Spec.preimage (T.fromSpecStalk t' ≫ p)
  have hφ : Spec.map φ = T.fromSpecStalk t' ≫ p := Spec.map_preimage _
  algebraize [φ.hom]
  have hP : P.asIdeal.comap (algebraMap V (T.presheaf.stalk t')) = ⊥ := by
    have : Spec.map φ P = (⊥ : PrimeSpectrum V) := by rw [hφ]; exact ht
    exact congrArg PrimeSpectrum.asIdeal this
  have hQ : (maximalIdeal (T.presheaf.stalk t')).comap (algebraMap V (T.presheaf.stalk t')) =
      maximalIdeal V := by
    have : Spec.map φ (closedPoint (T.presheaf.stalk t')) = closedPoint V := by
      rw [hφ]
      exact (Scheme.Hom.comp_apply _ _ _).trans
        ((congrArg p T.fromSpecStalk_closedPoint).trans ht')
    exact congrArg PrimeSpectrum.asIdeal this
  have hPp : P.asIdeal.IsPrime := P.isPrime
  obtain ⟨W, i₁, i₂, i₃, g, hg, hg'⟩ := TauCeti.exists_valuationRing_of_isPrime_le
    (le_maximalIdeal hPp.ne_top) hP hQ
  refine ⟨W, i₁, i₂, i₃, g.comp φ.hom, Spec.map (CommRingCat.ofHom g) ≫ T.fromSpecStalk t',
    hg, hg', ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp]
  rfl

/-- A family `f i : X i ⟶ Y` is v-surjective if and only if, for every morphism
`g : Spec V ⟶ Y` from the spectrum of a valuation domain, the specialization from the generic
to the closed point of `Spec V` lifts to the base change `X i ×[Y] Spec V` of some member of
the family. -/
theorem isVSurjective_iff_exists_specializes :
    IsVSurjective f ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (g : Spec (.of V) ⟶ Y),
        ∃ (i : ι) (t t' : ↥(pullback (f i) g)), t ⤳ t' ∧
          pullback.snd (f i) g t = (⊥ : PrimeSpectrum V) ∧
          pullback.snd (f i) g t' = closedPoint V := by
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun g => ⟨?_, ?_⟩
  · -- the images of the generic and the closed point of `Spec W`
    rintro ⟨i, W, _, _, _, e, h, he, _, hh⟩
    let l : Spec (.of W) ⟶ pullback (f i) g :=
      pullback.lift h (Spec.map (CommRingCat.ofHom e)) hh
    have hl : l ≫ pullback.snd (f i) g = Spec.map (CommRingCat.ofHom e) :=
      pullback.lift_snd _ _ _
    refine ⟨i, l (⊥ : PrimeSpectrum W), l (closedPoint W),
      (specializes_closedPoint _).map l.continuous, ?_, ?_⟩
    · exact (apply_apply_eq hl _).trans (PrimeSpectrum.ext (Ideal.comap_bot_of_injective e he))
    · exact (apply_apply_eq hl _).trans (comap_closedPoint e)
  · rintro ⟨i, t, t', h, ht, ht'⟩
    obtain ⟨W, i₁, i₂, i₃, e, l, he, he', hl⟩ :=
      exists_valuationRing_of_specializes (pullback.snd (f i) g) h ht ht'
    exact ⟨i, W, i₁, i₂, i₃, e, l ≫ pullback.fst (f i) g, he, he',
      by rw [Category.assoc, pullback.condition, ← Category.assoc, hl]⟩

/-- A morphism of affine schemes `Spec.map φ` is v-surjective if and only if `φ` is a v-cover of
rings. The family is constant over a nonempty index type. -/
theorem isVSurjective_specMap_iff {ι : Type*} [Nonempty ι] {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    IsVSurjective (fun _ : ι => Spec.map φ) ↔ φ.hom.IsVCover := by
  constructor
  · intro H
    rw [RingHom.isVCover_iff]
    intro V _ _ _ ψ
    obtain ⟨_, W, i₁, i₂, i₃, e, h, he, he', hh⟩ := H V (Spec.map (CommRingCat.ofHom ψ))
    refine ⟨W, i₁, i₂, i₃, e, (Spec.preimage h).hom, he, he', ?_⟩
    have : Spec.map (φ ≫ Spec.preimage h) =
        Spec.map (CommRingCat.ofHom ψ ≫ CommRingCat.ofHom e) := by
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hh]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  · intro H V _ _ _ g
    obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ :=
      (RingHom.isVCover_iff _).mp H V (Spec.preimage g).hom
    refine ⟨Classical.arbitrary ι, W, i₁, i₂, i₃, e, Spec.map (CommRingCat.ofHom ψ), he, he', ?_⟩
    have : φ ≫ CommRingCat.ofHom ψ = Spec.preimage g ≫ CommRingCat.ofHom e :=
      CommRingCat.hom_ext hψ
    rw [← Spec.map_comp, this, Spec.map_comp, Spec.map_preimage]

/-- A morphism of affine schemes is v-surjective if and only if the induced homomorphism on
global sections is a v-cover of rings. The family is constant over a nonempty index type. -/
theorem isVSurjective_iff_isVCover_appTop {ι : Type*} [Nonempty ι] {X Y : Scheme.{u}}
    [IsAffine X] [IsAffine Y] (f : X ⟶ Y) :
    IsVSurjective (fun _ : ι => f) ↔ f.appTop.hom.IsVCover := by
  rw [← isVSurjective_specMap_iff (ι := ι)]
  exact ⟨.of_isPullback fun _ => .of_horiz_isIso ⟨(Scheme.isoSpec_inv_naturality f).symm⟩,
    .of_isPullback fun _ => .of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality f⟩⟩

namespace IsVSurjective

/-- A jointly surjective family of flat morphisms is v-surjective. In particular Zariski, étale
and fpqc coverings are v-surjective. -/
theorem of_flat (hf : ∀ i, Flat (f i)) (hs : ∀ y : Y, ∃ i, y ∈ Set.range (f i)) :
    IsVSurjective f := by
  -- lift the closed point, then the generic point by going down
  rw [isVSurjective_iff_exists_specializes]
  intro V _ _ _ g
  obtain ⟨i, x, hx⟩ := hs (g (closedPoint V))
  obtain ⟨t', -, ht'⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f i) (g := g) x (closedPoint V) hx
  have := hf i
  obtain ⟨t, ht, ht₀⟩ := Flat.generalizingMap (pullback.snd (f i) g)
    (a := t') (b := (⊥ : PrimeSpectrum V)) (ht' ▸ specializes_closedPoint _)
  exact ⟨i, t, t', ht, ht₀, ht'⟩

/-- A jointly surjective family of universally closed morphisms is v-surjective. In particular
proper surjections are v-surjective. -/
theorem of_universallyClosed (hf : ∀ i, UniversallyClosed (f i))
    (hs : ∀ y : Y, ∃ i, y ∈ Set.range (f i)) : IsVSurjective f := by
  -- lift the generic point, then the closed point since the base change is a closed map
  rw [isVSurjective_iff_exists_specializes]
  intro V _ _ _ g
  obtain ⟨i, x, hx⟩ := hs (g (⊥ : PrimeSpectrum V))
  obtain ⟨t, -, ht⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f i) (g := g) x (⊥ : PrimeSpectrum V) hx
  have := hf i
  obtain ⟨t', ht', ht'₀⟩ := (pullback.snd (f i) g).isClosedMap.specializingMap
    (a := t) (b := closedPoint V) (ht ▸ specializes_closedPoint _)
  exact ⟨i, t, t', ht', ht, ht'₀⟩

/-- A jointly surjective family of closed immersions is v-surjective. The family need not be
finite: a morphism from the spectrum of a valuation domain factors through any closed subscheme
containing the image of its generic point. -/
theorem of_isClosedImmersion (hf : ∀ i, IsClosedImmersion (f i))
    (hs : ∀ y : Y, ∃ i, y ∈ Set.range (f i)) : IsVSurjective f :=
  of_universallyClosed (fun i => have := hf i; inferInstance) hs

end IsVSurjective

end AlgebraicGeometry
