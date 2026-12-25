/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.AlgebraicGeometry.LineBundle.AugmentedBaseLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Extension
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Picard
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Sections
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.AugmentedBaseLocus
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Pointwise

/-!
# The augmented base locus and semiampleness on the perfection

Let `X` be a scheme over `𝔽_p` with perfection `π : X^perf ⟶ X`, and `l` the class of a line bundle on
`X^perf`. If `X` is quasi-compact and quasi-separated, line bundles on `X^perf` and their sections
come from `X` up to powers of `p`. This file uses this to transfer results on semiampleness and
augmented base loci in characteristic `p` from `X` to `X^perf`.

Suppose that `X` is proper over a Noetherian ring, and let `B` be a closed subscheme of `X` such
that the augmented base locus of `l` lies over `B`. Then `l` is semiample exactly when its
restriction to `B^perf` is. In that case, every section of a positive power of `l` on `B^perf`
extends to `X^perf`. On `X` itself the corresponding result only extends some `p ^ e`-th power of a
section. On a perfect scheme, sections of line bundles have unique `p ^ e`-th roots, so no such power
is needed.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.extendsSectionsUpToPowers_fromPerfection`: sections on
  `X^perf` come from `X` up to powers of `p`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isSemiample_pullback_fromPerfection_iff`: a class on
  `X` is semiample exactly when its pullback to `X^perf` is.
* `TauCeti.AlgebraicGeometry.LineBundleClass.
  augmentedBaseLocus_eq_preimage_of_pullback_fromPerfection_eq_pow`: if `π^* a = l ^ (p ^ n)`, the
  augmented base locus of `l` is the preimage of that of `a`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.
  isSemiample_pullback_perfection_iff_of_augmentedBaseLocus_subset`: semiampleness on `X^perf` is
  detected on `B^perf`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.
  surjective_pullbackSections_perfection_of_augmentedBaseLocus_subset`: extension of sections from
  `B^perf` to `X^perf`.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. (2) 149 (1999), 253–286, Theorem 1.9.
* P. Cascini, J. McKernan and M. Mustaţă, *The augmented base locus in positive characteristic*,
  Proc. Edinb. Math. Soc. (2) 57 (2014), 79–87.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.6 and Section 8, where semiampleness is used on perfections.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open Scheme.Modules

variable {B X : Scheme.{u}} {p : ℕ} [Fact p.Prime]

/-! ### Sections on the perfection -/

section Sections

variable {hX : (p : Γ(X, ⊤)) = 0}

/-- Sections of line bundles on the perfection of a quasi-compact quasi-separated scheme `X` over
`𝔽_p` come from `X` up to powers of `p`. -/
theorem extendsSectionsUpToPowers_fromPerfection [CompactSpace X] [QuasiSeparatedSpace X]
    (a : LineBundleClass X) : (X.fromPerfection p hX).ExtendsSectionsUpToPowers p a := by
  refine Scheme.Hom.extendsSectionsUpToPowers_iff.mpr fun _ _ M _ s ↦ ?_
  obtain ⟨n, t, rfl⟩ := exists_sectionsToPerfection_eq hX s
  exact ⟨n, t, (tensorPowSection_sectionsToPerfection hX n t).symm⟩

/-- The nonvanishing locus of a section of a line bundle `π^* M` on the perfection `π : X^perf ⟶ X`
is the preimage of that of a section of a power of `M`. -/
private theorem exists_preimage_nonvanishingLocus_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (M : InvertibleSheaf X)
    (s : Γ((Scheme.Modules.pullback (X.fromPerfection p hX)).obj M.obj, ⊤)) :
    ∃ (n : ℕ) (t : Γ((M.objTensorPow (p ^ n)).obj, ⊤)),
      X.fromPerfection p hX ⁻¹ᵁ (M.objTensorPow (p ^ n)).obj.nonvanishingLocus t =
        ((Scheme.Modules.pullback (X.fromPerfection p hX)).obj M.obj).nonvanishingLocus s := by
  obtain ⟨n, t, h⟩ := Scheme.Hom.extendsSectionsUpToPowers_iff.mp
    (extendsSectionsUpToPowers_fromPerfection (hX := hX) (mk M)) 1 one_pos M (pow_one _).symm s
  exact ⟨n, t, Scheme.Hom.preimage_nonvanishingLocus_eq_of_mapTensorPowIso_hom_app_eq
    (Nat.pow_pos (Fact.out : p.Prime).pos) h⟩

/-- **Semiampleness is insensitive to perfection.** A line-bundle class on a quasi-compact
quasi-separated scheme `X` over `𝔽_p` is semiample exactly when its pullback to the perfection
`X^perf` is. -/
@[simp]
theorem isSemiample_pullback_fromPerfection_iff [CompactSpace X] [QuasiSeparatedSpace X]
    {a : LineBundleClass X} :
    (pullback (X.fromPerfection p hX) a).IsSemiample ↔ a.IsSemiample := by
  refine ⟨fun h ↦ isSemiample_iff_forall_exists_mem_nonvanishingLocus.mpr fun x ↦ ?_,
    fun h ↦ h.pullback _⟩
  obtain ⟨y, rfl⟩ := (X.fromPerfection p hX).surjective x
  obtain ⟨n, hn, hgen⟩ := isSemiample_iff.mp h
  obtain ⟨M, hM⟩ := mk_surjective (a ^ n)
  rw [← pullback_pow, ← hM, pullback_mk, isGloballyGenerated_mk_iff] at hgen
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen y
  obtain ⟨k, t, ht⟩ := exists_preimage_nonvanishingLocus_eq (hX := hX) M s
  exact ⟨n * p ^ k, Nat.mul_pos hn (Nat.pow_pos (Fact.out : p.Prime).pos), M.objTensorPow (p ^ k),
    by rw [mk_objTensorPow, hM, pow_mul], t, ht.ge hs⟩

/-- **The augmented base locus on the perfection.** Let `l` be a line-bundle class on the perfection
`π : X^perf ⟶ X`, and let `a` be a class on `X` whose pullback is a `p ^ n`-th power of `l`. Then
the augmented base locus of `l` is the preimage of that of `a`. If `X` is quasi-compact and
quasi-separated, every `l` has such an `a`, by `exists_pullback_fromPerfection_eq_pow`. -/
theorem augmentedBaseLocus_eq_preimage_of_pullback_fromPerfection_eq_pow
    {l : LineBundleClass (X.perfection p hX)} {a : LineBundleClass X} {n : ℕ}
    (h : pullback (X.fromPerfection p hX) a = l ^ p ^ n) :
    l.augmentedBaseLocus = X.fromPerfection p hX ⁻¹' a.augmentedBaseLocus := by
  have hp (k : ℕ) : 0 < p ^ k := Nat.pow_pos (Fact.out : p.Prime).pos
  refine compl_injective (Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
  · obtain ⟨N, hN, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp hx
    -- The ample class makes `X^perf`, hence `X`, quasi-compact and quasi-separated.
    have := hM.compactSpace
    have := hM.quasiSeparatedSpace
    let e := (IsUniversalHomeomorphism.isHomeomorph (X.fromPerfection p hX)).homeomorph
    have : CompactSpace X := e.compactSpace
    have : QuasiSeparatedSpace X := (quasiSeparatedSpace_congr e).mp inferInstance
    -- Up to powers of `p`, the line bundle `M` and its section `s` come from `X`.
    obtain ⟨m, b, hb⟩ := exists_pullback_fromPerfection_eq_pow (mk M)
    obtain ⟨M₀, hM₀⟩ := mk_surjective (b ^ p ^ n)
    have hπ : mk ((InvertibleSheaf.pullback (X.fromPerfection p hX)).obj M₀) =
        mk M ^ (p ^ m * p ^ n) := by
      rw [← pullback_mk, hM₀, pullback_pow, hb, pow_mul]
    obtain ⟨s₀, hs₀⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow
      (Nat.mul_pos (hp m) (hp n)) hπ s
    obtain ⟨k, t, ht⟩ := exists_preimage_nonvanishingLocus_eq (hX := hX) M₀ s₀
    refine notMem_augmentedBaseLocus_iff.mpr ⟨N * (p ^ m * p ^ k),
      Nat.mul_pos hN (Nat.mul_pos (hp m) (hp k)), M₀.objTensorPow (p ^ k), ?_, t,
      (ht.trans hs₀).ge hs⟩
    rw [← isAmple_pullback_fromPerfection_iff (hX := hX), pullback_mul, pullback_pow, pullback_inv,
      mk_objTensorPow, pullback_pow, h, pullback_mk, hπ]
    convert hM.pow (Nat.mul_pos (Nat.mul_pos (hp m) (hp n)) (hp k)) using 1
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 2
    ring
  · obtain ⟨N, hN, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp hx
    refine notMem_augmentedBaseLocus_iff.mpr ⟨p ^ n * N, Nat.mul_pos (hp n) hN,
      (InvertibleSheaf.pullback (X.fromPerfection p hX)).obj M, ?_,
      (X.fromPerfection p hX).pullbackSections M.obj ⊤ s,
      ((X.fromPerfection p hX).nonvanishingLocus_pullbackSections s).ge hs⟩
    simpa only [pullback_mul, pullback_pow, pullback_inv, pullback_mk, h, pow_mul] using
      hM.pullback (X.fromPerfection p hX)

/-- If the augmented base locus of `l` lies over the image of `i : B ⟶ X`, and `a` is a class on `X`
whose pullback to the perfection is a `p ^ n`-th power of `l`, then the augmented base locus of `a`
lies in the image of `i`. -/
private theorem augmentedBaseLocus_subset_range {i : B ⟶ X}
    {l : LineBundleClass (X.perfection p hX)} {a : LineBundleClass X} {n : ℕ}
    (h : pullback (X.fromPerfection p hX) a = l ^ p ^ n)
    (hB : l.augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i) :
    a.augmentedBaseLocus ⊆ Set.range i :=
  (X.fromPerfection p hX).surjective.preimage_subset_preimage_iff.mp
    ((augmentedBaseLocus_eq_preimage_of_pullback_fromPerfection_eq_pow h).ge.trans hB)

end Sections

/-! ### Extension of sections -/

/-- Let `N` be a line bundle on `X`, with pullback `π^* N` to the perfection. If sections extend
along `B ⟶ X` up to powers of `p`, then every section of `π^* N` on `B^perf` extends to `X^perf`. -/
private theorem surjective_pullbackSections_perfection_pullback_fromPerfection [CompactSpace B]
    [QuasiSeparatedSpace B] {hX : (p : Γ(X, ⊤)) = 0} {hB : (p : Γ(B, ⊤)) = 0} {i : B ⟶ X}
    {a : LineBundleClass X}
    (hi : i.ExtendsSectionsUpToPowers p a) {m : ℕ} (hm : 0 < m) {N : InvertibleSheaf X}
    (hN : mk N = a ^ m) :
    Function.Surjective ((i.perfection p hB hX).pullbackSections
      ((Scheme.Modules.pullback (X.fromPerfection p hX)).obj N.obj) ⊤) := by
  intro s
  let g := i.perfection p hB hX
  let π := X.fromPerfection p hX
  have hg : (g ≫ π).ExtendsSectionsUpToPowers p a := by
    rw [Scheme.Hom.perfection_fromPerfection]
    exact (extendsSectionsUpToPowers_fromPerfection _).comp hi
  let c := (pullbackComp g π).app N.obj
  have hc : Function.Injective (c.hom.app ⊤) := (ConcreteCategory.bijective_of_isIso _).injective
  obtain ⟨e, t, ht⟩ := Scheme.Hom.extendsSectionsUpToPowers_iff.mp hg m hm N hN (c.hom.app ⊤ s)
  -- The required section is the `p ^ e`-th root of the pullback of `t`.
  refine ⟨sectionsToPerfection hX N.obj e t, hc
    ((bijective_tensorPowSection_of_isPerfect _ (p := p) e ⊤).injective ?_)⟩
  -- Its `p ^ e`-th power and that of `s` both come from the pullback of `t` along `g ≫ π`.
  have h₁ : ((pullbackComp g π).hom.app _).app ⊤ (g.pullbackSections _ ⊤
      (π.pullbackSections _ ⊤ t)) = (g ≫ π).pullbackSections _ ⊤ t :=
    (congrArg _ (Scheme.Hom.pullbackSections_comp π _ ⊤ g t).symm).trans
      (Iso.modules_inv_hom_id_app_apply ((pullbackComp g π).app _) _ _)
  have h₂ := (g.pullbackSections_naturality _ ⊤ ((Scheme.Modules.pullback π).mapTensorPowIso N.obj
    (p ^ e)).hom (π.pullbackSections _ ⊤ t)).trans
      (congrArg _ (tensorPowSection_sectionsToPerfection hX e t).symm)
  have h₃ := g.mapTensorPowIso_hom_app_pullbackSectionsLE _ _ le_rfl
    (sectionsToPerfection hX N.obj e t) (p ^ e)
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at h₃
  refine Eq.trans ?_ ((congrArg _ h₁).trans ht)
  refine Eq.trans ?_ (Scheme.Hom.mapTensorPowIso_hom_app_pullbackComp_hom_app g π N.obj _ _).symm
  refine Eq.trans ?_ (congrArg _ ((congrArg _ h₂).trans h₃)).symm
  exact (tensorPowMap_app_tensorPowSection _ _ _).symm

/-- To extend sections of a line bundle `M` from one perfect scheme to another, it suffices to
extend sections of a line bundle isomorphic to `M^{⊗ p ^ n}`, by uniqueness and existence of
`p ^ n`-th roots. -/
private theorem surjective_pullbackSections_of_iso_tensorPow {Y Z : Scheme.{u}}
    [Scheme.IsPerfect Y p] [Scheme.IsPerfect Z p] {g : Y ⟶ Z} (M : InvertibleSheaf Z)
    {K : Z.Modules} {n : ℕ} (e : K ≅ TauCeti.tensorPow M.obj (p ^ n))
    (h : Function.Surjective (g.pullbackSections K ⊤)) :
    Function.Surjective (g.pullbackSections M.obj ⊤) := by
  intro s
  let φ := (Scheme.Modules.pullback g).mapIso e ≪≫
    (Scheme.Modules.pullback g).mapTensorPowIso M.obj (p ^ n)
  obtain ⟨r, hr⟩ := h (φ.inv.app ⊤ (tensorPowSection s (p ^ n)))
  obtain ⟨t, ht⟩ := (bijective_tensorPowSection_of_isPerfect M.obj (p := p) n ⊤).surjective
    (e.hom.app ⊤ r)
  have h' := g.mapTensorPowIso_hom_app_pullbackSectionsLE M.obj _ le_rfl t (p ^ n)
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at h'
  refine ⟨t, (bijective_tensorPowSection_of_isPerfect _ (p := p) n ⊤).injective (h'.symm.trans ?_)⟩
  refine (congrArg _ ((congrArg _ ht).trans
    (g.pullbackSections_naturality _ ⊤ e.hom r).symm)).trans ?_
  exact (congrArg (φ.hom.app ⊤) hr).trans (Iso.modules_inv_hom_id_app_apply φ ⊤ _)

/-! ### Main results -/

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
  {hX : (p : Γ(X, ⊤)) = 0} (hB : (p : Γ(B, ⊤)) = 0) {i : B ⟶ X} [IsClosedImmersion i]
  {l : LineBundleClass (X.perfection p hX)}

include f in
/-- **Semiampleness on the perfection is detected on the augmented base locus.** Let `X` be proper
over a Noetherian ring, with `p = 0` on `X`, and let `i : B ⟶ X` be a closed immersion. If the
augmented base locus of a class `l` on `X^perf` lies over the image of `i`, then `l` is semiample
exactly when its restriction to `B^perf` is. -/
theorem isSemiample_pullback_perfection_iff_of_augmentedBaseLocus_subset
    (hl : l.augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i) :
    (pullback (i.perfection p hB hX) l).IsSemiample ↔ l.IsSemiample := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := QuasiCompact.compactSpace_of_compactSpace i
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated i
  have hp (n : ℕ) : 0 < p ^ n := Nat.pow_pos (Fact.out : p.Prime).pos
  obtain ⟨n, a, ha⟩ := exists_pullback_fromPerfection_eq_pow l
  -- Both classes are semiample exactly when `a` and `i^* a` are.
  rw [← isSemiample_pow_iff (hp n), ← isSemiample_pow_iff (a := l) (hp n), ← pullback_pow, ← ha,
    pullback_comp, Scheme.Hom.perfection_fromPerfection, ← pullback_comp,
    isSemiample_pullback_fromPerfection_iff, isSemiample_pullback_fromPerfection_iff]
  exact isSemiample_pullback_iff_of_augmentedBaseLocus_subset f hX
    (augmentedBaseLocus_subset_range ha hl)

include f in
/-- **Extension of sections from the augmented base locus on the perfection.** Let `X` be proper
over a Noetherian ring, with `p = 0` on `X`, and let `i : B ⟶ X` be a closed immersion whose image
contains the image in `X` of the augmented base locus of a semiample class `l` on `X^perf`. If `M`
is a line bundle of class `l ^ m` with `m > 0`, then every section of `M` on `B^perf` extends to
`X^perf`. On `X` itself this holds only up to powers of `p`. -/
theorem IsSemiample.surjective_pullbackSections_perfection_of_augmentedBaseLocus_subset
    (h : l.IsSemiample) (hl : l.augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i)
    {m : ℕ} (hm : 0 < m) {M : InvertibleSheaf (X.perfection p hX)} (hM : mk M = l ^ m) :
    Function.Surjective ((i.perfection p hB hX).pullbackSections M.obj ⊤) := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := QuasiCompact.compactSpace_of_compactSpace i
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated i
  obtain ⟨n, a, ha⟩ := exists_pullback_fromPerfection_eq_pow l
  obtain ⟨N, hN⟩ := mk_surjective (a ^ m)
  have ha' : a.IsSemiample := by
    rw [← isSemiample_pullback_fromPerfection_iff (hX := hX), ha]
    exact h.pow _
  have hi : i.ExtendsSectionsUpToPowers p a :=
    Scheme.Hom.extendsSectionsUpToPowers_iff.mpr fun m hm M hM s ↦
      (ha'.eventually_exists_pullbackSections_eq_of_augmentedBaseLocus_subset f hX
        (augmentedBaseLocus_subset_range ha hl) hm hM s).exists
  -- The pullback of `N` to `X^perf` is isomorphic to `M^{⊗ p ^ n}`.
  have h' : mk ((InvertibleSheaf.pullback (X.fromPerfection p hX)).obj N) =
      mk (M.objTensorPow (p ^ n)) := by
    rw [← pullback_mk, hN, pullback_pow, ha, mk_objTensorPow, hM, pow_right_comm]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp h'
  exact surjective_pullbackSections_of_iso_tensorPow M e
    (surjective_pullbackSections_perfection_pullback_fromPerfection hi hm hN)


include f in
theorem eventually_exists_pullbackSections_perfection_eq (hX : (p : Γ(X, ⊤)) = 0) (hB : (p : Γ(B, ⊤)) = 0) (i : B ⟶ X) [IsClosedImmersion i]
    {L : InvertibleSheaf (X.perfection p hX)}
    (hl : (LineBundleClass.mk L).IsSemiample)
    (hloc : (LineBundleClass.mk L).augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i)
    {m : ℕ} (hm : 0 < m)
    (s : Γ((Scheme.Modules.pullback (i.perfection p hB hX)).obj (tensorPow L.obj m), ⊤)) :
    ∀ᶠ e in Filter.atTop, ∃ t : Γ(tensorPow (tensorPow L.obj m) (p ^ e), ⊤),
      ((Scheme.Modules.pullback (i.perfection p hB hX)).mapTensorPowIso _ (p ^ e)).hom.app ⊤
        ((i.perfection p hB hX).pullbackSections _ ⊤ t) =
          Scheme.Modules.tensorPowSection s (p ^ e) := by
  obtain ⟨r, rfl⟩ := hl.surjective_pullbackSections_perfection_of_augmentedBaseLocus_subset f hB
    hloc hm (mk_objTensorPow L m) s
  refine .of_forall fun e ↦ ⟨tensorPowSection r (p ^ e), ?_⟩
  have h := (i.perfection p hB hX).mapTensorPowIso_hom_app_pullbackSectionsLE
    (tensorPow L.obj m) _ le_rfl r (p ^ e)
  rwa [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at h

#print axioms eventually_exists_pullbackSections_perfection_eq
#print axioms isSemiample_pullback_perfection_iff_of_augmentedBaseLocus_subset
#check @extendsSectionsUpToPowers_fromPerfection
#check @isSemiample_pullback_fromPerfection_iff
#check @augmentedBaseLocus_eq_preimage_of_pullback_fromPerfection_eq_pow
#check @isSemiample_pullback_perfection_iff_of_augmentedBaseLocus_subset
#check @IsSemiample.surjective_pullbackSections_perfection_of_augmentedBaseLocus_subset
#check @surjective_pullbackSections_perfection_pullback_fromPerfection
#check @surjective_pullbackSections_of_iso_tensorPow
end TauCeti.AlgebraicGeometry.LineBundleClass
