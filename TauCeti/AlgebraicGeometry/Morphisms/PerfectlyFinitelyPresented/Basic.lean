/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import TauCeti.RingTheory.Perfect.FinitePresentation
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Perfectly finitely presented morphisms

Let `p` be a prime. A morphism `f : X ⟶ Y` of perfect schemes over `𝔽_p` is *locally perfectly
finitely presented* if it is given, on affine opens covering `X`, by ring maps `B → A` for which `A`
is the perfection of a finitely presented `B`-algebra (Bhatt–Scholze 2017, Definition 3.10). It is
*perfectly finitely presented* if it is moreover quasi-compact and quasi-separated. Perfect schemes
are rarely of finite type over each other, and this is the finiteness condition that takes the place
of finite presentation among them.

The condition has a geometric form that is used throughout: locally on `X`, there is a scheme `X₀`
locally of finite presentation over `Y`, a *model* of `X`, and a universal homeomorphism `X ⟶ X₀`
over `Y`. Such a universal homeomorphism from a perfect scheme is a perfection. Models restrict to
open subschemes, so the notion is local on the source and the target. They also pull back along
monomorphisms `Y' ⟶ Y`, so the notion does not change if `Y` is replaced by a subscheme through
which `f` factors.

The definitions make sense for all morphisms of schemes, but they are meant for perfect schemes. The
description by models and its consequences in this file only use that `p` vanishes on `X`.

## Main definitions

* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented p f`: `f` is locally perfectly finitely
  presented.
* `AlgebraicGeometry.PerfectlyFinitelyPresented p f`: `f` is perfectly finitely presented.

## Main results

* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.exists_model`,
  `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.of_model`: the description by models.
* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.of_openCover`,
  `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.of_forall_exists_resLE`: locality on the
  source and on the target.
* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.of_comp_mono`: cancellation of monomorphisms.
* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.perfection`,
  `AlgebraicGeometry.PerfectlyFinitelyPresented.perfection`: the perfection of a morphism (locally)
  of finite presentation is (locally) perfectly finitely presented.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Definition 3.10 and Proposition 3.11.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (p : ℕ)

/-- Every point of `X` has an affine open neighbourhood which `f : X ⟶ Y` maps into an affine open
of `Y`. -/
theorem Scheme.Hom.exists_isAffineOpen_le_preimage (x : X) :
    ∃ (U : Y.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧ x ∈ V ∧ V ≤ f ⁻¹ᵁ U := by
  have hx : x ∈ (⊤ : X.Opens) := trivial
  rw [← f.iSup_affineOpens_le_preimage_eq_top] at hx
  obtain ⟨⟨V, U, h⟩, hxV⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact ⟨U, V, U.property, V.property, hxV, h⟩

/-- A morphism `f : X ⟶ Y` of perfect schemes over `𝔽_p` is *locally perfectly finitely presented*
if `X` is covered by affine opens `Spec A` mapping into affine opens `Spec B` of `Y` such that
`B → A` is perfectly finitely presented: `A` is the perfection of a finitely presented `B`-algebra.
By `AlgebraicGeometry.locallyPerfectlyFinitelyPresented_iff_forall_appLE` the condition then holds
for all such affine opens. Bhatt–Scholze 2017, Definition 3.10 and Proposition 3.11 (i). -/
class LocallyPerfectlyFinitelyPresented (p : ℕ) (f : X ⟶ Y) : Prop where
  /-- Every point has an affine neighbourhood on which `f` is perfectly finitely presented. -/
  exists_appLE : ∀ x : X, ∃ (U : Y.affineOpens) (V : X.affineOpens) (_ : x ∈ V.val)
    (e : V.val ≤ f ⁻¹ᵁ U.val), (f.appLE U V e).hom.PerfectlyFinitePresentation p

/-- A morphism of perfect schemes is *perfectly finitely presented* if it is locally perfectly
finitely presented, quasi-compact and quasi-separated. The last two conditions hold automatically
for quasi-compact quasi-separated `X` and `Y`, the case considered by Bhatt–Scholze 2017,
Proposition 3.11. -/
class PerfectlyFinitelyPresented (p : ℕ) (f : X ⟶ Y) : Prop
    extends LocallyPerfectlyFinitelyPresented p f, QuasiCompact f, QuasiSeparated f

namespace LocallyPerfectlyFinitelyPresented

variable {f p}

/-- A morphism locally of finite presentation is locally perfectly finitely presented. This applies
to étale morphisms, open immersions and isomorphisms. -/
instance [LocallyOfFinitePresentation f] : LocallyPerfectlyFinitelyPresented p f where
  exists_appLE x := by
    obtain ⟨U, V, hU, hV, hxV, hVU⟩ := f.exists_isAffineOpen_le_preimage x
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVU,
      (f.finitePresentation_appLE hU hV hVU).perfectlyFinitePresentation⟩

section Model

variable [Fact p.Prime]

/-- Around every point of the source there is a model, namely the spectrum of the finitely presented
algebra in the definition. -/
private theorem exists_model_aux (hX : (p : Γ(X, ⊤)) = 0) [LocallyPerfectlyFinitelyPresented p f]
    (x : X) :
    ∃ (V : X.Opens) (_ : x ∈ V) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y) (π : V.toScheme ⟶ X₀),
      LocallyOfFinitePresentation f₀ ∧ IsUniversalHomeomorphism π ∧ π ≫ f₀ = V.ι ≫ f := by
  obtain ⟨⟨U, hU : IsAffineOpen U⟩, ⟨V, hV : IsAffineOpen V⟩, hx, e, h⟩ :=
    exists_appLE (p := p) (f := f) x
  obtain ⟨A₀, _, g₀, φ, hg₀, _, h⟩ := RingHom.perfectlyFinitePresentation_iff_exists_isPRadical.1 h
  have hA : (p : Γ(X, V)) = 0 := Scheme.natCast_app_eq_zero hX V
  refine ⟨V, hx, Spec (.of A₀), Spec.map (CommRingCat.ofHom g₀) ≫ hU.fromSpec,
    hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ), ?_, ?_, ?_⟩
  · have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom g₀)) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 hg₀
    infer_instance
  · have : IsPRadical (CommRingCat.ofHom φ).hom p := ‹_›
    have := IsUniversalHomeomorphism.SpecMap_of_isPRadical (CommRingCat.ofHom φ) p hA
    infer_instance
  · have h' : f.appLE U V e = CommRingCat.ofHom g₀ ≫ CommRingCat.ofHom φ :=
      CommRingCat.hom_ext h.symm
    rw [Category.assoc, ← Spec.map_comp_assoc, ← h', IsAffineOpen.SpecMap_appLE_fromSpec f hU hV,
      IsAffineOpen.isoSpec_hom_fromSpec_assoc]

/-- **Local models.** Let `p` vanish on `X` and let `f : X ⟶ Y` be locally perfectly finitely
presented. Every point has arbitrarily small open neighbourhoods `V` with a *model* over `Y`: a
scheme `X₀` locally of finite presentation over `Y` with a universal homeomorphism `V ⟶ X₀` over
`Y`. If `X` is perfect and `p` vanishes on `Y`, this universal homeomorphism identifies `V` with the
perfection of `X₀` (`AlgebraicGeometry.Scheme.IsPerfect.isIso_homPerfectionEquiv_symm`). -/
theorem exists_model (hX : (p : Γ(X, ⊤)) = 0) [LocallyPerfectlyFinitelyPresented p f] {x : X}
    {U : X.Opens} (hx : x ∈ U) :
    ∃ (V : X.Opens) (_ : x ∈ V) (_ : V ≤ U) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y) (π : V.toScheme ⟶ X₀),
      LocallyOfFinitePresentation f₀ ∧ IsUniversalHomeomorphism π ∧ π ≫ f₀ = V.ι ≫ f := by
  obtain ⟨V, hxV, X₀, f₀, π, _, _, h⟩ := exists_model_aux (f := f) hX x
  let e := IsUniversalHomeomorphism.homeomorph π
  let W : X₀.Opens := ⟨e.symm ⁻¹' (V.ι ⁻¹ᵁ U), (V.ι ⁻¹ᵁ U).isOpen.preimage e.symm.continuous⟩
  have hW : π ⁻¹ᵁ W = V.ι ⁻¹ᵁ U := by
    ext y
    simp [W, e]
  have hW' : V.ι ''ᵁ (π ⁻¹ᵁ W) = V ⊓ U := by
    rw [hW, V.ι.image_preimage_eq_opensRange_inf, V.opensRange_ι]
  have : IsUniversalHomeomorphism (π ∣_ W) :=
    IsZariskiLocalAtTarget.restrict (P := @IsUniversalHomeomorphism) ‹_› _
  let i : (V ⊓ U).toScheme ≅ (π ⁻¹ᵁ W).toScheme :=
    X.isoOfEq hW'.symm ≪≫ (V.ι.isoImage (π ⁻¹ᵁ W)).symm
  refine ⟨V ⊓ U, ⟨hxV, hx⟩, inf_le_right, W, W.ι ≫ f₀, i.hom ≫ π ∣_ W, inferInstance,
    inferInstance, ?_⟩
  rw [Category.assoc, morphismRestrict_ι_assoc, h]
  simp [i]

/-- A model on an open part of `X` gives charts of `f`: if `j : V ⟶ X` is an open immersion and
`V ⟶ X₀` is a universal homeomorphism over `Y` to a scheme locally of finite presentation over `Y`,
then `f` is perfectly finitely presented on affine opens around the points of `V`. -/
theorem exists_appLE_of_model (hX : (p : Γ(X, ⊤)) = 0) {V X₀ : Scheme.{u}}
    (j : V ⟶ X) [IsOpenImmersion j] (π : V ⟶ X₀) (f₀ : X₀ ⟶ Y)
    [IsUniversalHomeomorphism π] [LocallyOfFinitePresentation f₀] (h : π ≫ f₀ = j ≫ f) (v : V) :
    ∃ (U : Y.affineOpens) (W : X.affineOpens) (_ : j v ∈ W.val)
      (e : W.val ≤ f ⁻¹ᵁ U.val), (f.appLE U W e).hom.PerfectlyFinitePresentation p := by
  obtain ⟨U, W, hU, hW, hxW, hle⟩ := f₀.exists_isAffineOpen_le_preimage (π v)
  have := hW.isUniversalHomeomorphism_specMap_app π
  have : IsPRadical (π.app W).hom p :=
    CommRingCat.isPRadical_of_isUniversalHomeomorphism _
      (Scheme.natCast_app_eq_zero (Scheme.natCast_eq_zero_of_hom j hX) _)
  let i := j.appIso (π ⁻¹ᵁ W)
  have : IsPRadical i.inv.hom p := .of_ringEquiv i.symm.commRingCatIsoToRingEquiv
  have hj : π ⁻¹ᵁ W ≤ j ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← h, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono π hle
  have hj' : j ''ᵁ (π ⁻¹ᵁ W) ≤ f ⁻¹ᵁ U := Set.image_subset_iff.2 hj
  refine ⟨⟨U, hU⟩, ⟨j ''ᵁ (π ⁻¹ᵁ W), (hW.preimage π).image_of_isOpenImmersion j⟩,
    ⟨v, hxW, rfl⟩, hj', ?_⟩
  have key : f.appLE U (j ''ᵁ (π ⁻¹ᵁ W)) hj' = (f₀.appLE U W hle ≫ π.app W) ≫ i.inv := by
    rw [Iso.eq_comp_inv, ← π.appLE_eq_app, Scheme.Hom.appLE_comp_appLE]
    simp only [h, i, Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  exact key ▸ (RingHom.PerfectlyFinitePresentation.of_isPRadical
    (f₀.finitePresentation_appLE hU hW hle) (π.app W).hom).comp_isPRadical i.inv.hom

/-- **A universal homeomorphism followed by a morphism locally of finite presentation is locally
perfectly finitely presented**, if `p` vanishes on the source. -/
theorem of_model (hX : (p : Γ(X, ⊤)) = 0) {X₀ : Scheme.{u}}
    (π : X ⟶ X₀) (f₀ : X₀ ⟶ Y)
    [IsUniversalHomeomorphism π] [LocallyOfFinitePresentation f₀] :
    LocallyPerfectlyFinitelyPresented p (π ≫ f₀) where
  exists_appLE x := exists_appLE_of_model hX (𝟙 X) π f₀ (by simp) x

/-- Being locally perfectly finitely presented is local on the source. -/
theorem of_openCover (hX : (p : Γ(X, ⊤)) = 0) (𝒰 : X.OpenCover)
    (h : ∀ i, LocallyPerfectlyFinitelyPresented p (𝒰.f i ≫ f)) :
    LocallyPerfectlyFinitelyPresented p f where
  exists_appLE x := by
    obtain ⟨y, hy⟩ := 𝒰.covers x
    obtain ⟨V, hyV, -, X₀, f₀, π, _, _, hπ⟩ :=
      exists_model (f := 𝒰.f (𝒰.idx x) ≫ f) (Scheme.natCast_eq_zero_of_hom (𝒰.f _) hX)
        (Opens.mem_top y)
    have hx : (V.ι ≫ 𝒰.f _) ⟨y, hyV⟩ = x :=
      (Scheme.Hom.comp_apply _ _ _).trans hy
    exact hx ▸ exists_appLE_of_model hX (V.ι ≫ 𝒰.f _) π f₀ (by simpa using hπ) ⟨y, hyV⟩

/-- The restriction of a locally perfectly finitely presented morphism to an open subscheme of the
source is locally perfectly finitely presented. -/
theorem comp_of_isOpenImmersion (hX : (p : Γ(X, ⊤)) = 0) {U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] [LocallyPerfectlyFinitelyPresented p f] :
    LocallyPerfectlyFinitelyPresented p (j ≫ f) where
  exists_appLE u := by
    obtain ⟨V, hxV, hVU, X₀, f₀, π, _, _, hπ⟩ :=
      exists_model (f := f) hX (show j u ∈ j.opensRange from ⟨u, rfl⟩)
    let l : V.toScheme ⟶ U := IsOpenImmersion.lift j V.ι (by rw [V.range_ι]; exact hVU)
    have hl : l ≫ j = V.ι := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion (l ≫ j) := hl ▸ inferInstance
    have := IsOpenImmersion.of_comp l j
    have hu : l ⟨j u, hxV⟩ = u := j.isOpenEmbedding.injective
      ((Scheme.Hom.comp_apply l j _).symm.trans (congrArg (· ⟨j u, hxV⟩) hl))
    exact hu ▸ exists_appLE_of_model (Scheme.natCast_eq_zero_of_hom j hX) l π f₀
      (by rw [hπ, reassoc_of% hl]) ⟨j u, hxV⟩

/-- A morphism is locally perfectly finitely presented if its composite with a monomorphism is. The
base change of a model of the composite along the monomorphism is a model. -/
theorem of_comp_mono (hX : (p : Γ(X, ⊤)) = 0) (f : X ⟶ Y) (j : Y ⟶ Z) [Mono j]
    [LocallyPerfectlyFinitelyPresented p (f ≫ j)] : LocallyPerfectlyFinitelyPresented p f where
  exists_appLE x := by
    obtain ⟨V, hxV, -, X₀, f₀, π, _, _, hπ⟩ := exists_model (f := f ≫ j) hX (Opens.mem_top x)
    let l : V.toScheme ⟶ pullback f₀ j := pullback.lift π (V.ι ≫ f) (by rw [hπ, Category.assoc])
    have hl : l ≫ pullback.fst f₀ j = π := pullback.lift_fst _ _ _
    have : IsUniversalHomeomorphism l :=
      MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism)
        (IsPullback.of_id_snd_comp_mono l (pullback.fst f₀ j)).flip (hl ▸ ‹_›)
    exact exists_appLE_of_model hX V.ι l (pullback.snd f₀ j) (pullback.lift_snd _ _ _) ⟨x, hxV⟩

/-- A locally perfectly finitely presented morphism followed by a morphism locally of finite
presentation is locally perfectly finitely presented. -/
theorem comp_of_locallyOfFinitePresentation (hX : (p : Γ(X, ⊤)) = 0)
    (f : X ⟶ Y) (g : Y ⟶ Z) [LocallyPerfectlyFinitelyPresented p f]
    [LocallyOfFinitePresentation g] : LocallyPerfectlyFinitelyPresented p (f ≫ g) where
  exists_appLE x := by
    obtain ⟨V, hxV, -, X₀, f₀, π, _, _, hπ⟩ := exists_model (f := f) hX (Opens.mem_top x)
    exact exists_appLE_of_model hX V.ι π (f₀ ≫ g) (by rw [reassoc_of% hπ]) ⟨x, hxV⟩

/-- The morphism `V ⟶ U` induced by a locally perfectly finitely presented morphism on opens of the
source and the target is locally perfectly finitely presented. -/
theorem resLE (hX : (p : Γ(X, ⊤)) = 0) (f : X ⟶ Y)
    [LocallyPerfectlyFinitelyPresented p f] {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) :
    LocallyPerfectlyFinitelyPresented p (f.resLE U V e) := by
  have : LocallyPerfectlyFinitelyPresented p (f.resLE U V e ≫ U.ι) := by
    rw [Scheme.Hom.resLE_comp_ι]
    exact comp_of_isOpenImmersion hX V.ι
  exact of_comp_mono (Scheme.natCast_eq_zero_of_hom V.ι hX) (f.resLE U V e) U.ι

/-- Being locally perfectly finitely presented can be checked on opens of the source and the
target around every point of the source. -/
theorem of_forall_exists_resLE (hX : (p : Γ(X, ⊤)) = 0) (f : X ⟶ Y)
    (h : ∀ x : X, ∃ (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U), x ∈ V ∧
      LocallyPerfectlyFinitelyPresented p (f.resLE U V e)) :
    LocallyPerfectlyFinitelyPresented p f := by
  choose U V e hxV hV using h
  have hcov : TopologicalSpace.IsOpenCover V :=
    top_le_iff.1 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxV x⟩
  refine of_openCover hX (X.openCoverOfIsOpenCover V hcov) fun x ↦ ?_
  have := hV x
  have := comp_of_locallyOfFinitePresentation (Scheme.natCast_eq_zero_of_hom (V x).ι hX)
    (f.resLE _ _ (e x)) (U x).ι
  rwa [Scheme.Hom.resLE_comp_ι] at this

/-- **The perfection of a morphism locally of finite presentation is locally perfectly finitely
presented.** The comparison morphism `X^perf ⟶ X ×_Y Y^perf` is a universal homeomorphism to a
scheme locally of finite presentation over `Y^perf`. -/
instance perfection {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    LocallyPerfectlyFinitelyPresented p (f.perfection p hX hY) := by
  rw [← f.perfectionToPullback_snd]
  exact of_model (X.natCast_perfection_eq_zero p hX) _ _

end Model

end LocallyPerfectlyFinitelyPresented

namespace PerfectlyFinitelyPresented

/-- A morphism of finite presentation is perfectly finitely presented. -/
instance [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] :
    PerfectlyFinitelyPresented p f where

/-- The perfection of a morphism of finite presentation is perfectly finitely presented. -/
instance perfection [Fact p.Prime] {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    [QuasiCompact f] [QuasiSeparated f] (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    PerfectlyFinitelyPresented p (f.perfection p hX hY) where

end PerfectlyFinitelyPresented

end AlgebraicGeometry
