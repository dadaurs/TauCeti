/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Perfection.AugmentedBaseLocus

import P7a.ClosedImmersion
import P7a.LineBundle
import P7a.Transport

/-!
# Extension of sections from closed subfunctors

Let `X` be a proper scheme over `𝔽_p` and `Y = X^perf`. The positivity theorem for line bundles in
characteristic `p` extends sections of positive powers of a line bundle `L` from `B^perf` to `Y`, if
`B` is a closed subscheme of `X` that contains the augmented base locus of `L`, and the restriction
of `L` to `B^perf` is semiample. This file states it for modules on functors of perfect rings, in
the form in which it is used for functors that are not yet known to be schemes.

Let `ψ` be a map from the functor of points of `Y` to a functor `G`, let `D` be a module on `G`, and
suppose that `L` represents `ψ^* D`. Let `G'` be a functor over `G` which is represented by a scheme
on which `D` corresponds to an ample line bundle, and suppose that `ψ` maps `B^perf` to `G'`. Then
the restriction of `L` to `B^perf` is a pullback of an ample line bundle, hence semiample. So every
section over `G'` of a positive power of `D` agrees on `B^perf` with a section over `Y`
(`TauCeti.exists_section_pullback_eval_eq`).

The closed subscheme `B` is often known only through its points over perfect fields.
`TauCeti.exists_isClosedImmersion_iff_of_forall_exists_section` constructs it from sections of a
line bundle on `Y` that vanish at exactly these points.

## Main results

* `TauCeti.exists_section_pullback_eval_eq`: extension of sections.
* `TauCeti.exists_isClosedImmersion_iff_of_forall_exists_section`: closed subschemes from sections.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.6 and proof of Theorem 8.3.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- Let `g : B ⟶ Y` be a morphism of perfect schemes such that the sections of a module `E` extend
from `B` to `Y`, and let `E` represent `ψ^* D`, for a map `ψ` from the functor of points of `Y` to
`G`. Then sections of the pullback of `D` to `B` extend to sections of `ψ^* D`. -/
theorem surjective_pullbackSection_of_surjective_pullbackSections {B Y : Scheme.{u}}
    [B.IsPerfect p] [Y.IsPerfect p] {g : B ⟶ Y} {E : Y.Modules}
    (hg : Function.Surjective (g.pullbackSections E ⊤)) {M : PointModule (perfectPoints p Y)}
    (φ : (pointModuleFunctor p Y).obj E ≅ M) :
    Function.Surjective (PointModule.pullbackSection (perfectPointsMap p g) (M := M)) := by
  intro u
  let P := (pointModuleFunctorPullbackIso p g).app E
  -- The section of `g^* E` given by `u`, and an extension of it to `Y`.
  let u' := PointModule.mapSection P.hom (PointModule.mapSection
    ((PointModule.pullback (perfectPointsMap p g)).map φ.inv) u)
  obtain ⟨r, hr⟩ := hg (Scheme.Modules.pointModuleSectionsEquiv (p := p) _ u')
  refine ⟨PointModule.mapSection φ.hom ((E.pointModuleSectionsEquiv (p := p)).symm r),
    PointModule.sections_ext fun A y ↦ ?_⟩
  let a := PointModule.eval ((E.pointModuleSectionsEquiv (p := p)).symm r) (y ≫ g)
  have ha : PointModule.appAt P.hom y a = PointModule.appAt P.hom y
      (PointModule.appAt φ.inv (y ≫ g) (PointModule.eval u y)) := by
    refine (g.appAt_pointModuleFunctorPullbackIso_hom_eval E y r).trans ?_
    rw [hr, Equiv.symm_apply_apply]
    exact (PointModule.eval_mapSection _ _ y).trans
      (congrArg _ (PointModule.eval_mapSection _ _ y))
  refine (PointModule.eval_pullbackSection (perfectPointsMap p g) _ y).trans
    ((PointModule.eval_mapSection φ.hom _ _).trans
      ((congrArg _ ((PointModule.bijective_appAt_hom P y).injective ha)).trans ?_))
  exact congr(PointModule.appAt $(φ.inv_hom_id) (y ≫ g) (PointModule.eval u y))

/-- **Closed sets from sections.** Let `Q` be a property of the points of a perfect scheme `Y` over
perfect fields, and `L` a line bundle on `Y`. Suppose that for every point `x` without this property
some section of `L` does not vanish at `x` but vanishes at all points with the property `Q`. Then
these are the points which lie in a closed subset `Z` of `Y`, and the sections of `L` generate `L`
outside `Z`. In particular `Q x` depends only on the image of `x` in the space `Y`. -/
private theorem exists_isClosed_mem_iff_of_forall_exists_section {Y : Scheme.{u}} [Y.IsPerfect p]
    (L : InvertibleSheaf Y)
    {Q : ∀ K : PerfAlg.{u} p, (Spec K.obj ⟶ Y) → Prop}
    (hQ : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ Y), ¬ Q K x →
      ∃ s : ((pointModuleFunctor p Y).obj L.obj).sections, PointModule.eval s x ≠ 0 ∧
        ∀ (K' : PerfAlg.{u} p) (_ : IsField K'.obj) (x' : Spec K'.obj ⟶ Y),
          Q K' x' → PointModule.eval s x' = 0) :
    ∃ Z : Set Y, IsClosed Z ∧ (∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ Y)
      (z : Spec K.obj), x z ∈ Z ↔ Q K x) ∧
        ∀ y ∉ Z, ∃ s : Γ(L.obj, ⊤), y ∈ L.obj.nonvanishingLocus s := by
  let U : Set (Γ(L.obj, ⊤)) := {s | ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ Y),
    Q K x → PointModule.eval ((L.obj.pointModuleSectionsEquiv (p := p)).symm s) x = 0}
  have key {K : PerfAlg.{u} p} (hK : IsField K.obj) (x : Spec K.obj ⟶ Y) (z : Spec K.obj) :
      (∃ s ∈ U, x z ∈ L.obj.nonvanishingLocus s) ↔ ¬ Q K x := by
    refine ⟨fun ⟨s, hs, hz⟩ h ↦ ?_, fun h ↦ ?_⟩
    · exact (eval_ne_zero_iff_mem_nonvanishingLocus L hK x z _).mpr
        (by rwa [Equiv.apply_symm_apply]) (hs K hK x h)
    · obtain ⟨s, hs, hs'⟩ := hQ K hK x h
      refine ⟨L.obj.pointModuleSectionsEquiv s, fun K' hK' x' h' ↦ ?_,
        (eval_ne_zero_iff_mem_nonvanishingLocus L hK x z s).mp hs⟩
      rw [Equiv.symm_apply_apply]
      exact hs' K' hK' x' h'
  refine ⟨(⋃ s ∈ U, (L.obj.nonvanishingLocus s : Set Y))ᶜ,
    (isOpen_biUnion fun s _ ↦ (L.obj.nonvanishingLocus s).isOpen).isClosed_compl,
    fun K hK x z ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Set.mem_compl_iff, Set.mem_iUnion₂, not_iff_comm, ← key hK x z]
    simp only [exists_prop, SetLike.mem_coe]
  · obtain ⟨s, -, hs⟩ := Set.mem_iUnion₂.mp (not_not.mp hy)
    exact ⟨s, hs⟩

/-- **Closed subschemes from sections.** Let `Q` be a property of points of the perfection of `X`
over perfect fields, and `L` a line bundle on `X^perf`. Suppose that for every point `x` without
this property some section of `L` does not vanish at `x` but vanishes at all points with the
property `Q`. Then these are the points of `B^perf` for a closed subscheme `B` of `X`, and the
sections of `L` generate `L` outside `B`. -/
theorem exists_isClosedImmersion_iff_of_forall_exists_section {X : Scheme.{u}}
    {hX : (p : Γ(X, ⊤)) = 0} (L : InvertibleSheaf (X.perfection p hX))
    {Q : ∀ K : PerfAlg.{u} p, (Spec K.obj ⟶ X.perfection p hX) → Prop}
    (hQ : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ X.perfection p hX),
      ¬ Q K x → ∃ s : ((pointModuleFunctor p _).obj L.obj).sections, PointModule.eval s x ≠ 0 ∧
        ∀ (K' : PerfAlg.{u} p) (_ : IsField K'.obj) (x' : Spec K'.obj ⟶ X.perfection p hX),
          Q K' x' → PointModule.eval s x' = 0) :
    ∃ (B : Scheme.{u}) (hB : (p : Γ(B, ⊤)) = 0) (i : B ⟶ X) (_ : IsClosedImmersion i),
      (∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : Spec K.obj ⟶ X.perfection p hX),
        Q K x ↔ ∃ y, y ≫ i.perfection p hB hX = x) ∧
      ∀ y ∉ X.fromPerfection p hX ⁻¹' Set.range i, ∃ s : Γ(L.obj, ⊤),
        y ∈ L.obj.nonvanishingLocus s := by
  obtain ⟨Z, hZ, hQZ, hZL⟩ := exists_isClosed_mem_iff_of_forall_exists_section L hQ
  -- Let `B` be the reduced subscheme on the image of `Z` in `X`, which has the same space as
  -- `X^perf`.
  let π := X.fromPerfection p hX
  have hπ : IsHomeomorph π := IsUniversalHomeomorphism.isHomeomorph π
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨π '' Z, hπ.isClosedMap Z hZ⟩
  have hI : Set.range I.subschemeι = π '' Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hB : (p : Γ(I.subscheme, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom I.subschemeι hX
  refine ⟨I.subscheme, hB, I.subschemeι, inferInstance, fun K hK x ↦ ?_, fun y hy ↦ hZL y ?_⟩
  · let := hK.toField
    rw [Scheme.exists_comp_perfection_eq_iff, hI, Set.range_subset_iff]
    refine ⟨fun h z ↦ ⟨x z, (hQZ K hK x z).mpr h, rfl⟩, fun h ↦ ?_⟩
    obtain ⟨z', hz', h'⟩ := h (IsLocalRing.closedPoint K.obj)
    exact (hQZ K hK x _).mp (hπ.injective h' ▸ hz')
  · rwa [hI, hπ.injective.preimage_image] at hy

variable {G G' : PerfAlg.{u} p ⥤ Type u} {ι : G' ⟶ G} {D : PointModule G}
  {R : Type u} [CommRing R] [IsNoetherianRing R] {B X Y' : Scheme.{u}}

/-- **Extension of sections from a closed subfunctor.** Let `X` be proper over a Noetherian ring,
with `p = 0` on `X`, let `i : B ⟶ X` be a closed immersion, and let `L` be a line bundle on `X^perf`
whose augmented base locus lies over `B`. Suppose that `L` represents the pullback of a module `D`
along a map `ψ` from the functor of points of `X^perf` to `G`, that `ψ` maps the points of `B^perf`
to `G'`, by a map `σ`, and that `G'` is represented by a scheme `Y'` on which `D` corresponds to an
ample line bundle. Then every section over `G'` of a positive power of `D` agrees on `B^perf` with a
section over `X^perf`. -/
theorem exists_section_pullback_eval_eq (f : X ⟶ Spec (.of R)) [IsProper f]
    {hX : (p : Γ(X, ⊤)) = 0} (hB : (p : Γ(B, ⊤)) = 0) {i : B ⟶ X} [IsClosedImmersion i]
    {L : InvertibleSheaf (X.perfection p hX)}
    (hl : (LineBundleClass.mk L).augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i)
    {ψ : perfectPoints p (X.perfection p hX) ⟶ G}
    (hL : Nonempty ((pointModuleFunctor p _).obj L.obj ≅ (PointModule.pullback ψ).obj D))
    (e : G' ≅ perfectPoints p Y') {L' : InvertibleSheaf Y'} (hL' : (LineBundleClass.mk L').IsAmple)
    (h : Nonempty ((pointModuleFunctor p Y').obj L'.obj ≅
      (PointModule.pullback (e.inv ≫ ι)).obj D))
    {σ : perfectPoints p (B.perfection p hB) ⟶ G'}
    (hσ : σ ≫ ι = perfectPointsMap p (i.perfection p hB hX) ≫ ψ) {m : ℕ} (hm : 0 < m)
    (t : ((PointModule.pullback ι).obj (tensorPow D m)).sections) :
    ∃ s : ((PointModule.pullback ψ).obj (tensorPow D m)).sections,
      ∀ (A : PerfAlg.{u} p) (y : Spec A.obj ⟶ B.perfection p hB)
        (hy : G.map (𝟙 A) (ψ.app A (y ≫ i.perfection p hB hX)) = ι.app A (σ.app A y)),
        (tensorPow D m : PointModule G).restrict (𝟙 A) hy
          (PointModule.eval s (y ≫ i.perfection p hB hX)) = PointModule.eval t (σ.app A y) := by
  let g := i.perfection p hB hX
  -- The restriction of `L` to `B^perf` is the pullback of `L'`, so it is semiample.
  obtain ⟨β, hβ⟩ := (bijective_perfectPointsMap (p := p)).surjective (σ ≫ e.hom)
  have hgL : (LineBundleClass.pullback g (LineBundleClass.mk L)).IsSemiample := by
    have hβι : perfectPointsMap p β ≫ e.inv ≫ ι = perfectPointsMap p g ≫ ψ := by
      rw [hβ, Category.assoc, e.hom_inv_id_assoc, hσ]
    have h₁ := nonempty_pointModuleFunctor_pullback_iso h β
    rw [hβι] at h₁
    have h₂ : LineBundleClass.pullback β (LineBundleClass.mk L') =
        LineBundleClass.pullback g (LineBundleClass.mk L) := by
      rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
      exact nonempty_pointModuleFunctor_iso_iff.mp
        (h₁.map2 (fun a b ↦ a ≪≫ b.symm) (nonempty_pointModuleFunctor_pullback_iso hL g))
    exact h₂ ▸ hL'.isSemiample.pullback β
  have hs := ((LineBundleClass.isSemiample_pullback_perfection_iff_of_augmentedBaseLocus_subset
    f hB hl).mp hgL).surjective_pullbackSections_perfection_of_augmentedBaseLocus_subset f hB hl hm
      (LineBundleClass.mk_objTensorPow L m)
  have := L.isQuasicoherent_obj
  obtain ⟨φ⟩ := nonempty_pointModuleFunctor_tensorPow_iso hL m
  exact PointModule.exists_section_eval_eq_of_surjective hσ
    (surjective_pullbackSection_of_surjective_pullbackSections hs φ) t

end TauCeti
