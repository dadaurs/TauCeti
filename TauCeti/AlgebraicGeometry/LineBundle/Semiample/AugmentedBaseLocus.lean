/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AugmentedBaseLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Extension
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.EffectiveCartierDivisor
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Pointwise
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Semiampleness and the augmented base locus in characteristic `p`

Let `X` be proper over a Noetherian ring in which the prime `p` vanishes, for instance projective
over a field of characteristic `p`, let `L` be a line bundle on `X` and `B` a closed subscheme that
contains the augmented base locus of `L`. This file shows that `L` is semiample exactly when its
restriction to `B` is. In that case every section of a positive power of `L` on `B` extends to `X`
after replacing it by its `p ^ e`-th power for a large `e`.

By restricting further, such powers of sections extend to every closed subscheme of `X`. If `L` is
nef, on a scheme projective over a field, and `B` is its exceptional locus, the first statement is a
theorem of Keel. Here `L` is not assumed to be nef. The first statement fails in characteristic
zero, also for nef and big `L`, by an example in Section 3 of Keel's paper.

The hypothesis on `B` means that for every point `x` outside `B` one can write `L^{⊗ N} ≅ A ⊗ M`
with `N > 0`, `A` ample and `M` a line bundle with a section that does not vanish at `x`. In
particular it holds if `B` is the set of common zeros of some sections of one such `M`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.isSemiample_of_extendsSectionsUpToPowers`: `L` is
  semiample if `L|_B` is and its sections extend up to powers of `p`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isSemiample_pullback_iff_of_augmentedBaseLocus_subset`:
  `L` is semiample exactly when `L|_B` is.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.
  eventually_exists_pullbackSections_eq_of_augmentedBaseLocus_subset`: the extension of
  `s ^ (p ^ e)`, for `e` large, from `B` to `X`.

## Proof

The extension of sections is proved by Noetherian induction on `X`. If `B` contains all points of
`X`, it is a statement on nilpotent thickenings. Otherwise let `X₁` be the closure of a generic
point `η` of `X` outside `B`, with its reduced structure, and let `s` be a section of `M` that does
not vanish at `η`, where `L^{⊗ N} ≅ A ⊗ M` with `A` ample. The zeros of `s` on the integral scheme
`X₁` are an effective Cartier divisor `D`. Let `W` be a closed subscheme containing `B`, `D` and the
other components of `X`, but not `η`. By induction sections extend from `B` to `W`, up to powers of
`p`, and `L|_W` is semiample. The case of an effective divisor gives the extension from `W ∩ X₁`,
which contains `D`, to `X₁`. The sections on `W` and `X₁` glue to one on `W ∪ X₁`, and `X` is a
nilpotent thickening of this union. So a single component is treated at a time, and no section of a
power of `M` is needed that is nonzero at all generic points.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. (2) 149 (1999), 253–286, Theorem 1.9.
* P. Cascini, J. McKernan and M. Mustaţă, *The augmented base locus in positive characteristic*,
  Proc. Edinb. Math. Soc. (2) 57 (2014), 79–87, Corollaries 3.4 and 3.6.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 8, where Keel's theorem gives the semiampleness of a line bundle.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open Scheme.IdealSheafData

variable {B X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {l : LineBundleClass X}

/-! ### Semiampleness from the extension of sections -/

/-- **Semiampleness from the extension of sections.** Let `i : B ⟶ X` be a morphism whose image
contains the augmented base locus of `l`, for instance a surjection. If `i^* l` is semiample, and
sections of its positive powers extend along `i` up to powers of `p`, then `l` is semiample. -/
theorem isSemiample_of_extendsSectionsUpToPowers [CompactSpace X] {i : B ⟶ X}
    (hB : l.augmentedBaseLocus ⊆ Set.range i) (hl : (pullback i l).IsSemiample)
    (h : i.ExtendsSectionsUpToPowers p l) : l.IsSemiample := by
  refine isSemiample_iff_forall_exists_mem_nonvanishingLocus.mpr fun x ↦ ?_
  by_cases hx : x ∈ Set.range i
  · obtain ⟨b, rfl⟩ := hx
    obtain ⟨n, hn, hgen⟩ := isSemiample_iff.mp hl
    obtain ⟨M, hM⟩ := mk_surjective (l ^ n)
    rw [← pullback_pow, ← hM, pullback_mk, isGloballyGenerated_mk_iff] at hgen
    obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen b
    -- An extension of a power of `s` does not vanish at the image of `b`.
    obtain ⟨e, t, ht⟩ := Scheme.Hom.extendsSectionsUpToPowers_iff.mp h n hn M hM s
    have hp : 0 < p ^ e := Nat.pow_pos (Fact.out : p.Prime).pos
    exact ⟨n * p ^ e, Nat.mul_pos hn hp, M.objTensorPow (p ^ e),
      by rw [mk_objTensorPow, hM, pow_mul], t,
      (Scheme.Hom.preimage_nonvanishingLocus_eq_of_mapTensorPowIso_hom_app_eq hp ht).ge hs⟩
  · exact exists_mem_nonvanishingLocus_of_notMem_augmentedBaseLocus fun h ↦ hx (hB h)

/-! ### Extension of sections -/

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
  (hX : (p : Γ(X, ⊤)) = 0)

include f hX in
/-- The extension from `V(I) ∩ V(J)` to an integral closed subscheme `V(I)`. Suppose that
`l ^ N = a * [M]` with `a` ample, that `s` is a section of `M` which is not zero on `V(I)`, and that
`V(J)` contains the zero scheme `D` of `s` on `V(I)`. If `l` is semiample on `V(J)`, sections of its
positive powers extend from `V(I) ∩ V(J)` to `V(I)` up to powers of `p`. -/
private theorem extendsSectionsUpToPowers_inclusion_sup {I J : X.IdealSheafData}
    [IsIntegral I.subscheme] {N : ℕ} {M : InvertibleSheaf X} (ha : (l ^ N * (mk M)⁻¹).IsAmple)
    {s : Γ(M.obj, ⊤)} (hs : I.subschemeι.pullbackSections M.obj ⊤ s ≠ 0)
    (hJ : J ≤ (((InvertibleSheaf.pullback I.subschemeι).obj M).zeroIdealSheaf
      (I.subschemeι.pullbackSections M.obj ⊤ s)).map I.subschemeι)
    (hl : (pullback J.subschemeι l).IsSemiample) :
    (inclusion (le_sup_left : I ≤ I ⊔ J)).ExtendsSectionsUpToPowers p
      (pullback I.subschemeι l) := by
  let M₁ := (InvertibleSheaf.pullback I.subschemeι).obj M
  let D := M₁.zeroIdealSheaf (I.subschemeι.pullbackSections M.obj ⊤ s)
  have hD : D.IsEffectiveCartier := M₁.isEffectiveCartier_zeroIdealSheaf hs
  have h : pullback I.subschemeι l ^ N =
      pullback I.subschemeι (l ^ N * (mk M)⁻¹) * (mk hD.toInvertibleSheaf)⁻¹ := by
    rw [M₁.mk_toInvertibleSheaf_zeroIdealSheaf hs, inv_inv, pullback_mul, pullback_inv,
      pullback_mk, inv_mul_cancel_right, pullback_pow]
  have hX₁ := Scheme.natCast_eq_zero_of_hom I.subschemeι hX
  -- `D_red` lies in `V(J)`.
  have hDJ : J ≤ (D.radical.subschemeι ≫ I.subschemeι).ker := by
    rw [← map_ker, ker_subschemeι]
    exact hJ.trans (map_mono _ D.le_radical)
  have hlD : (pullback D.radical.subschemeι (pullback I.subschemeι l)).IsSemiample := by
    rw [pullback_comp, ← IsClosedImmersion.lift_fac J.subschemeι
      (D.radical.subschemeι ≫ I.subschemeι) (J.ker_subschemeι.trans_le hDJ), ← pullback_comp]
    exact hl.pullback _
  have hker : (inclusion (le_sup_left : I ≤ I ⊔ J)).ker ≤ D.radical := by
    let q := IsClosedImmersion.lift (I ⊔ J).subschemeι (D.radical.subschemeι ≫ I.subschemeι)
      ((I ⊔ J).ker_subschemeι.trans_le (sup_le
        (I.ker_subschemeι.ge.trans (Scheme.Hom.le_ker_comp _ _)) hDJ))
    have hq : q ≫ inclusion le_sup_left = D.radical.subschemeι := by
      rw [← cancel_mono I.subschemeι, Category.assoc, inclusion_subschemeι]
      exact IsClosedImmersion.lift_fac _ _ _
    calc _ ≤ (q ≫ inclusion le_sup_left).ker := Scheme.Hom.le_ker_comp _ _
      _ = _ := by rw [hq, ker_subschemeι]
  refine Scheme.Hom.extendsSectionsUpToPowers_iff.mpr fun m hm K hK t ↦ ?_
  exact (IsSemiample.eventually_exists_pullbackSections_eq_tensorPowSection hD
    (I.subschemeι ≫ f) (ha.pullback I.subschemeι) h hX₁ hlD _ hker hm hK t).exists

/-- If the closed subscheme `B` contains the augmented base locus of `l` but not all of `X`, then
`X` is the union of an integral closed subscheme `V(I)` and a smaller closed subscheme `V(J)`
containing `B`, such that the hypotheses of `extendsSectionsUpToPowers_inclusion_sup` hold. -/
private theorem exists_isIntegral_subscheme_and_support_inf_eq_top [IsNoetherian X] {i : B ⟶ X}
    [IsClosedImmersion i] (hi : Set.range i ≠ Set.univ)
    (hB : l.augmentedBaseLocus ⊆ Set.range i) :
    ∃ (I J : X.IdealSheafData) (_ : IsIntegral I.subscheme) (N : ℕ) (M : InvertibleSheaf X)
      (s : Γ(M.obj, ⊤)), (l ^ N * (mk M)⁻¹).IsAmple ∧
        I.subschemeι.pullbackSections M.obj ⊤ s ≠ 0 ∧
        J ≤ (((InvertibleSheaf.pullback I.subschemeι).obj M).zeroIdealSheaf
          (I.subschemeι.pullbackSections M.obj ⊤ s)).map I.subschemeι ∧
        J ≤ i.ker ∧ J.support ≠ ⊤ ∧ (I ⊓ J).support = ⊤ := by
  have hiC := i.isClosedEmbedding.isClosed_range
  -- Take a generic point `η` of `X` outside `B`, and an open `V` contained in its closure.
  obtain ⟨η, hηX, hη⟩ : ∃ η ∈ genericPoints X, η ∉ Set.range i := by
    by_contra! h
    exact hi (Set.univ_subset_iff.mp (genericPoints.closure.ge.trans (closure_minimal h hiC)))
  obtain ⟨V, hV, ⟨y, hy⟩, hVη⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hηX
  have hηV : η ∈ V := (isGenericPoint_closure.mem_open_set_iff hV).mpr ⟨y, hVη hy, hy⟩
  obtain ⟨N, -, M, ha, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp fun h ↦ hη (hB h)
  let I := vanishingIdeal ⟨closure {η}, isClosed_closure⟩
  let D := ((InvertibleSheaf.pullback I.subschemeι).obj M).zeroIdealSheaf
    (I.subschemeι.pullbackSections M.obj ⊤ s)
  have hs₁ (y : I.subscheme) (hy : I.subschemeι y = η) : y ∈ (((InvertibleSheaf.pullback
      I.subschemeι).obj M).obj).nonvanishingLocus (I.subschemeι.pullbackSections M.obj ⊤ s) :=
    (I.subschemeι.nonvanishingLocus_pullbackSections s).ge (by rwa [Scheme.Hom.mem_preimage, hy])
  refine ⟨I, i.ker * vanishingIdeal ⟨Vᶜ, hV.isClosed_compl⟩ * D.map I.subschemeι, inferInstance, N,
    M, s, ha, fun h ↦ ?_, mul_le_of_le_one_left bot_le le_top,
    (mul_le_of_le_one_right bot_le le_top).trans (mul_le_of_le_one_right bot_le le_top),
    fun h ↦ ?_, ?_⟩
  · have h' := hs₁ _ (subschemeι_genericPoint_vanishingIdeal_closure_singleton η)
    rw [h] at h'
    exact (Scheme.Modules.nonvanishingLocus_zero _).le h'
  · -- The point `η` does not lie in `V(J)`.
    have hηJ := h.ge (Set.mem_univ η)
    simp only [support_mul, support_vanishingIdeal, support_map] at hηJ
    obtain (hη' | hη') | hη' := hηJ
    · exact hη ((i.support_ker.trans hiC.closure_eq).le hη')
    · exact hη' hηV
    · -- Otherwise `η` is the image of a zero of `s` on `V(I)`.
      obtain ⟨y, hy, hyη⟩ := (I.subschemeι.isClosedEmbedding.isClosedMap _
        (Closeds.isClosed _)).closure_eq.le hη'
      exact (((InvertibleSheaf.pullback I.subschemeι).obj M).notMem_support_zeroIdealSheaf_iff _
        y).mpr (hs₁ y hyη) hy
  · refine top_unique fun x _ ↦ ?_
    by_cases hx : x ∈ V
    · exact gc.monotone_l inf_le_left ((support_vanishingIdeal _).ge (hVη hx))
    · refine gc.monotone_l inf_le_right ?_
      rw [support_mul, support_mul, support_vanishingIdeal]
      exact .inl (.inr hx)

/-- If `B` contains the augmented base locus of `l` and lies in a closed subscheme `Y`, then `B`
contains the augmented base locus of the restriction of `l` to `Y`. -/
private theorem augmentedBaseLocus_pullback_subset_range {Y : Scheme.{u}} {i : B ⟶ X}
    {i' : B ⟶ Y} {j : Y ⟶ X} [IsClosedImmersion j] (h : i' ≫ j = i)
    (hB : l.augmentedBaseLocus ⊆ Set.range i) :
    (pullback j l).augmentedBaseLocus ⊆ Set.range i' := by
  intro y hy
  obtain ⟨b, hb⟩ := hB (augmentedBaseLocus_pullback_subset _ l hy)
  exact ⟨b, j.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply, h, hb])⟩

include f hX in
/-- The inductive step: sections extend from `B` to `X` up to powers of `p` if, for every closed
subscheme `V(J)` of `X` which contains `B` and is not all of `X`, they extend from `B` to `V(J)`. -/
private theorem extendsSectionsUpToPowers_of_forall_support_ne_top {i : B ⟶ X} [IsClosedImmersion i]
    (hB : l.augmentedBaseLocus ⊆ Set.range i) (hl : (pullback i l).IsSemiample)
    (ih : ∀ (J : X.IdealSheafData) (i' : B ⟶ J.subscheme), J.support ≠ ⊤ → i' ≫ J.subschemeι = i →
      i'.ExtendsSectionsUpToPowers p (pullback J.subschemeι l)) :
    i.ExtendsSectionsUpToPowers p l := by
  have : IsNoetherian X := isNoetherian_of_finiteType f
  by_cases hi : Set.range i = Set.univ
  · refine .of_isNilpotent_ker hX (Scheme.IdealSheafData.isNilpotent_of_support_eq_top _
      (SetLike.coe_injective ?_))
    rw [i.support_ker, hi, closure_univ, Closeds.coe_top]
  obtain ⟨I, J, _, N, M, s, ha, hs, hJ, hJi, hJ₀, hIJ⟩ :=
    exists_isIntegral_subscheme_and_support_inf_eq_top hi hB
  -- By induction, sections extend from `B` to `V(J)`, and `l` is semiample on `V(J)`.
  let i' := IsClosedImmersion.lift J.subschemeι i (J.ker_subschemeι.trans_le hJi)
  have hi' : i' ≫ J.subschemeι = i := IsClosedImmersion.lift_fac _ _ _
  have hi'J := ih J i' hJ₀ hi'
  have hlJ : (pullback J.subschemeι l).IsSemiample := by
    have := QuasiCompact.compactSpace_of_compactSpace J.subschemeι
    exact isSemiample_of_extendsSectionsUpToPowers (augmentedBaseLocus_pullback_subset_range hi' hB)
      (by rwa [pullback_comp, hi']) hi'J
  -- Sections extend from `V(J)` to `V(I ⊓ J)`, by gluing, and then to `X`.
  have hIJl : (inclusion (inf_le_right : I ⊓ J ≤ J)).ExtendsSectionsUpToPowers p
      (pullback (I ⊓ J).subschemeι l) :=
    .of_commSq (commSq_inclusion I J) (isPullback_app_inclusion I J) (by
      rw [pullback_comp, inclusion_subschemeι]
      exact extendsSectionsUpToPowers_inclusion_sup f hX ha hs hJ hlJ)
  have hnil : (I ⊓ J).subschemeι.ExtendsSectionsUpToPowers p l :=
    .of_isNilpotent_ker hX (by
      rw [ker_subschemeι]
      exact Scheme.IdealSheafData.isNilpotent_of_support_eq_top _ hIJ)
  have h := hi'J.comp (by simpa only [inclusion_subschemeι] using hIJl.comp hnil)
  rwa [hi'] at h

include f hX in
/-- Sections of positive powers of `l` extend up to powers of `p` from a closed subscheme `B` which
contains the augmented base locus of `l` and on which `l` is semiample. -/
private theorem extendsSectionsUpToPowers_of_isSemiample_pullback {i : B ⟶ X} [IsClosedImmersion i]
    (hB : l.augmentedBaseLocus ⊆ Set.range i) (hl : (pullback i l).IsSemiample) :
    i.ExtendsSectionsUpToPowers p l := by
  have : IsNoetherian X := isNoetherian_of_finiteType f
  -- Noetherian induction on the image `C` of a closed immersion `g : Y ⟶ X`.
  suffices h : ∀ (C : Closeds X) (Y : Scheme.{u}) (g : Y ⟶ X) [IsClosedImmersion g],
      Set.range g = C → ∀ (l : LineBundleClass Y) (i : B ⟶ Y) [IsClosedImmersion i],
        l.augmentedBaseLocus ⊆ Set.range i → (pullback i l).IsSemiample →
          i.ExtendsSectionsUpToPowers p l from
    h ⊤ X (𝟙 X) (by simp) l i hB hl
  intro C
  induction C using WellFoundedLT.induction with
  | _ C ih =>
    intro Y g _ hg l i _ hB hl
    refine extendsSectionsUpToPowers_of_forall_support_ne_top (g ≫ f)
      (Scheme.natCast_eq_zero_of_hom g hX) hB hl fun J i' hJ hi' ↦ ?_
    have : IsClosedImmersion (i' ≫ J.subschemeι) := by rwa [hi']
    have : IsClosedImmersion i' := .of_comp_isClosedImmersion i' J.subschemeι
    have hlt : Set.range (J.subschemeι ≫ g) ⊂ C := by
      rw [← hg, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, range_subschemeι,
        ← Set.image_univ]
      exact g.isClosedEmbedding.injective.image_strictMono
        (Set.ssubset_univ_iff.mpr fun h ↦ hJ (SetLike.coe_injective h))
    exact ih ⟨_, (J.subschemeι ≫ g).isClosedEmbedding.isClosed_range⟩ hlt _ (J.subschemeι ≫ g) rfl
      _ i' (augmentedBaseLocus_pullback_subset_range hi' hB) (by rwa [pullback_comp, hi'])

/-! ### Main results -/

include f hX in
/-- **Semiampleness is detected on the augmented base locus.** Let `X` be proper over a Noetherian
ring, with `p = 0` on `X`, and let `i : B ⟶ X` be a closed immersion whose image contains the
augmented base locus of the class `l`. Then `l` is semiample exactly when its restriction to `B`
is. -/
theorem isSemiample_pullback_iff_of_augmentedBaseLocus_subset {i : B ⟶ X} [IsClosedImmersion i]
    (hB : l.augmentedBaseLocus ⊆ Set.range i) : (pullback i l).IsSemiample ↔ l.IsSemiample :=
  have := QuasiCompact.compactSpace_of_compactSpace f
  ⟨fun h ↦ isSemiample_of_extendsSectionsUpToPowers hB h
    (extendsSectionsUpToPowers_of_isSemiample_pullback f hX hB h), fun h ↦ h.pullback i⟩

include f hX in
/-- **Extension of Frobenius powers of sections from the augmented base locus.** Let `X` be proper
over a Noetherian ring, with `p = 0` on `X`, let `l` be a semiample class and `i : B ⟶ X` a closed
immersion whose image contains the augmented base locus of `l`. Let `M` be a line bundle of class
`l ^ m` with `m > 0`. For every section `s` of `i^* M` and all large `e`, the section `s ^ (p ^ e)`
is the pullback of a section of `M^{⊗ p ^ e}`. -/
theorem IsSemiample.eventually_exists_pullbackSections_eq_of_augmentedBaseLocus_subset
    {i : B ⟶ X} [IsClosedImmersion i] (hl : l.IsSemiample)
    (hB : l.augmentedBaseLocus ⊆ Set.range i) {m : ℕ} (hm : 0 < m) {M : InvertibleSheaf X}
    (hM : mk M = l ^ m) (s : Γ((Scheme.Modules.pullback i).obj M.obj, ⊤)) :
    ∀ᶠ e in Filter.atTop, ∃ t : Γ(TauCeti.tensorPow M.obj (p ^ e), ⊤),
      ((Scheme.Modules.pullback i).mapTensorPowIso M.obj (p ^ e)).hom.app ⊤
        (i.pullbackSections _ ⊤ t) = Scheme.Modules.tensorPowSection s (p ^ e) :=
  (extendsSectionsUpToPowers_of_isSemiample_pullback f hX hB (hl.pullback i)).eventually hm hM s

end TauCeti.AlgebraicGeometry.LineBundleClass
