/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Extending Frobenius powers of sections along thickenings

Let `X` be a scheme over `𝔽_p`, `i : Y ⟶ X` a closed immersion with nilpotent ideal sheaf `J`, and
`M` a line bundle on `X`. A section `s` of `i^* M` need not extend to `X`, but its power
`s ^ (p ^ e)`, a section of `i^* (M^{⊗ p ^ e})`, does as soon as `J ^ (p ^ e) = 0`. Indeed `s` lifts
locally to `X`, and the `p ^ e`-th powers of two local lifts agree, because
`(a + b) ^ (p ^ e) = a ^ (p ^ e) + b ^ (p ^ e)` and `b ^ (p ^ e) = 0` for `b` in `J`.

Consequently a line bundle on `X` is semiample if its restriction to `Y` is. This fails in
characteristic zero: on `X = E ×_k Spec k[ε]`, for an elliptic curve `E` over `k`, there are line
bundles of infinite order whose restriction to `E` is trivial.

If the ideal sheaf `J` of a closed subscheme `Y` is not nilpotent, choose an ideal sheaf `K ≤ J`
that contains a power of `J`. Then `s ^ (p ^ e)` extends to `V(K)` for `e` large, and further to `X`
if `H¹(X, M^{⊗ p ^ e} ⊗ K) = 0`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.tensorPowSection_eq_of_pullbackSections_eq`: if `J ^ n = 0` and
  `n ≤ p ^ e`, two sections of `M` with the same restriction to `Y` have the same `p ^ e`-th power.
* `AlgebraicGeometry.Scheme.Hom.exists_pullbackSections_eq_tensorPowSection`: under the same
  condition, the `p ^ e`-th power of a section of `i^* M` extends to `X`.
* `AlgebraicGeometry.Scheme.Hom.exists_pullbackSections_eq_tensorPowSection_of_cohomology`: the
  extension of `s ^ (p ^ e)` from a closed subscheme, if `H¹(X, M^{⊗ p ^ e} ⊗ K) = 0`.
* `AlgebraicGeometry.Scheme.Hom.preimage_nonvanishingLocus_eq_of_mapTensorPowIso_hom_app_eq`: an
  extension of a power of `s` vanishes at the image of a point exactly when `s` vanishes there.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isSemiample_pullback_iff_of_isNilpotent_ker`: a line
  bundle on `X` is semiample exactly when its restriction to `Y` is.

An extension of `s ^ (p ^ e)` is a section `t` of `M^{⊗ p ^ e}` whose pullback corresponds to
`s ^ (p ^ e)` under the canonical isomorphism `i^* (M^{⊗ p ^ e}) ≅ (i^* M)^{⊗ p ^ e}`.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. (2) 149 (1999), 253–286, Lemma 1.4, for finite universal homeomorphisms.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- Every point has arbitrarily small affine neighbourhoods on which a line bundle `M` is generated
by a section. -/
private theorem exists_isAffineOpen_nonvanishingLocus_eq
    (M : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {U : X.Opens}
    {x : X} (hx : x ∈ U) :
    ∃ V ≤ U, x ∈ V ∧ IsAffineOpen V ∧ ∃ g : Γ(M, V), M.nonvanishingLocus g = V := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  obtain ⟨g, hg⟩ := M.exists_mem_nonvanishingLocus_of_isAffineOpen hW hxW
  have hle := M.nonvanishingLocus_le g
  exact ⟨M.nonvanishingLocus g, hle.trans hWU, hg, hW.nonvanishingLocus g,
    M.presheaf.map (homOfLE hle).op g, by rw [nonvanishingLocus_map, inf_idem]⟩

/-- **Extensions of powers have the same zeros.** Let `t` be a section of `M^{⊗ n}`, `n > 0`, whose
pullback along `g` is the `n`-th power of a section `s` of `g^* M`. Then the nonvanishing locus of
`s` is the preimage of that of `t`. -/
theorem preimage_nonvanishingLocus_eq_of_mapTensorPowIso_hom_app_eq {g : Y ⟶ X} {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {U : X.Opens} {n : ℕ} (hn : 0 < n)
    {t : Γ(TauCeti.tensorPow M n, U)} {s : Γ((pullback g).obj M, g ⁻¹ᵁ U)}
    (h : ((pullback g).mapTensorPowIso M n).hom.app (g ⁻¹ᵁ U) (g.pullbackSections _ U t) =
      tensorPowSection s n) :
    g ⁻¹ᵁ (TauCeti.tensorPow M n).nonvanishingLocus t =
      ((pullback g).obj M).nonvanishingLocus s := by
  rw [← nonvanishingLocus_pullbackSections, ← nonvanishingLocus_tensorPowSection s hn, ← h,
    nonvanishingLocus_hom_app]

/-- **Frobenius powers of sections depend only on their restriction modulo nilpotents.** Let `p = 0`
on `X`, and let `i : Y ⟶ X` have ideal sheaf `J` with `J ^ n = 0`. If two sections of a line bundle
on `X` have the same pullback to `Y`, their `p ^ e`-th powers are equal for `n ≤ p ^ e`. -/
theorem tensorPowSection_eq_of_pullbackSections_eq (i : Y ⟶ X) [QuasiCompact i] {p : ℕ}
    [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {n e : ℕ} (hi : i.ker ^ n = 0) (hn : n ≤ p ^ e)
    {M : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {U : X.Opens}
    {s t : Γ(M, U)} (h : i.pullbackSections M U s = i.pullbackSections M U t) :
    tensorPowSection s (p ^ e) = tensorPowSection t (p ^ e) := by
  refine TopCat.Presheaf.IsSheaf.section_ext (TauCeti.tensorPow M (p ^ e)).isSheaf fun x hx ↦ ?_
  -- Near `x`, on an affine open `V`, the sections are multiples `a • g` and `b • g` of a generator.
  obtain ⟨V, hVU, hxV, hV, g, hg⟩ := exists_isAffineOpen_nonvanishingLocus_eq M hx
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus hg.ge
    (M.presheaf.map (homOfLE hVU).op s)
  obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus hg.ge
    (M.presheaf.map (homOfLE hVU).op t)
  dsimp only at ha hb
  -- The coordinates `a` and `b` agree on `Y`, so `a - b` is nilpotent and `a ^ p ^ e = b ^ p ^ e`.
  have hab : i.app V a = i.app V b := by
    refine injective_smul_of_le_nonvanishingLocus (s := i.pullbackSections M V g)
      (by rw [nonvanishingLocus_pullbackSections, hg]) ?_
    dsimp only
    rw [← map_smulₛₗ, ← map_smulₛₗ, ha, hb, ← pullbackSections_restrict,
      ← pullbackSections_restrict, h]
  have hpow : a ^ p ^ e = b ^ p ^ e := by
    have h0 := IdealSheafData.pow_eq_zero_of_mem_ideal hi hn ⟨V, hV⟩ (a := a - b)
      (by rw [ker_apply, RingHom.mem_ker, map_sub, hab, sub_self])
    obtain _ | _ := subsingleton_or_charP hX V
    · exact Subsingleton.elim _ _
    · rwa [sub_pow_char_pow, sub_eq_zero] at h0
  refine ⟨V, hVU, hxV, (map_tensorPowSection _ s _).trans (.trans ?_
    (map_tensorPowSection _ t _).symm)⟩
  rw [← ha, ← hb, tensorPowSection_smul, tensorPowSection_smul, hpow]

/-- Sections of a line bundle lift locally along a closed immersion. -/
private theorem exists_mem_pullbackSections_eq (i : Y ⟶ X) [IsClosedImmersion i] {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {U : X.Opens}
    (s : Γ((pullback i).obj M, i ⁻¹ᵁ U)) {x : X} (hx : x ∈ U) :
    ∃ (V : X.Opens) (hVU : V ≤ U) (_ : x ∈ V) (t : Γ(M, V)), i.pullbackSections M V t =
      ((pullback i).obj M).presheaf.map (homOfLE (i.preimage_mono hVU)).op s := by
  obtain ⟨V, hVU, hxV, hV, g, hg⟩ := exists_isAffineOpen_nonvanishingLocus_eq M hx
  obtain ⟨a', ha'⟩ := surjective_smul_of_le_nonvanishingLocus (s := i.pullbackSections M V g)
    (by rw [nonvanishingLocus_pullbackSections, hg])
    (((pullback i).obj M).presheaf.map (homOfLE (i.preimage_mono hVU)).op s)
  obtain ⟨a, rfl⟩ := i.app_surjective V hV a'
  exact ⟨V, hVU, hxV, a • g, (map_smulₛₗ _ a g).trans ha'⟩

/-- **Frobenius powers of sections extend along thickenings.** Let `p = 0` on `X`, let `i : Y ⟶ X`
be a closed immersion whose ideal sheaf `J` satisfies `J ^ n = 0`, and `M` a line bundle on `X`. For
`n ≤ p ^ e`, the `p ^ e`-th power of every section of `i^* M` is the pullback of a section of
`M^{⊗ p ^ e}`. -/
theorem exists_pullbackSections_eq_tensorPowSection (i : Y ⟶ X) [IsClosedImmersion i] {p : ℕ}
    [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {n e : ℕ} (hi : i.ker ^ n = 0) (hn : n ≤ p ^ e)
    {M : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {U : X.Opens}
    (s : Γ((pullback i).obj M, i ⁻¹ᵁ U)) :
    ∃ t : Γ(TauCeti.tensorPow M (p ^ e), U),
      ((pullback i).mapTensorPowIso M (p ^ e)).hom.app (i ⁻¹ᵁ U) (i.pullbackSections _ U t) =
        tensorPowSection s (p ^ e) := by
  choose V hVU hxV r hr using fun x : U ↦ i.exists_mem_pullbackSections_eq s x.property
  -- The `p ^ e`-th powers of the local lifts agree on overlaps, so they glue.
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨(TauCeti.tensorPow M (p ^ e)).presheaf, (TauCeti.tensorPow M (p ^ e)).isSheaf⟩ :
      TopCat.Sheaf Ab X) V U (fun x ↦ homOfLE (hVU x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
    (fun x ↦ tensorPowSection (r x) (p ^ e)) fun x y ↦ by
      refine (map_tensorPowSection _ _ _).trans (.trans ?_ (map_tensorPowSection _ _ _).symm)
      refine i.tensorPowSection_eq_of_pullbackSections_eq hX hi hn ?_
      rw [← pullbackSections_restrict, ← pullbackSections_restrict, hr, hr,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      -- Both sides restrict `s` along a morphism of opens with the same source and target.
      rfl
  refine ⟨t, TopCat.Presheaf.IsSheaf.section_ext
    (TauCeti.tensorPow ((pullback i).obj M) (p ^ e)).isSheaf
    fun y hy ↦ ⟨i ⁻¹ᵁ V ⟨i y, hy⟩, i.preimage_mono (hVU _), hxV ⟨i y, hy⟩, ?_⟩⟩
  -- On the preimage of `V`, both sides are the power of the pullback of the local lift.
  refine (((pullback i).mapTensorPowIso M (p ^ e)).hom.naturality_apply
    (homOfLE (i.preimage_mono (hVU ⟨i y, hy⟩))) (i.pullbackSections _ U t)).symm.trans
      (.trans ?_ (map_tensorPowSection _ s (p ^ e)).symm)
  have h := i.mapTensorPowIso_hom_app_pullbackSectionsLE M _ le_rfl (r ⟨i y, hy⟩) (p ^ e)
  rw [pullbackSectionsLE_self, pullbackSectionsLE_self, hr, ← ht ⟨i y, hy⟩] at h
  exact (congrArg _ (i.pullbackSections_restrict _ _ _ t)).trans h

/-- The comparison `(g ≫ f)^* (M^{⊗ n}) ≅ ((g ≫ f)^* M)^{⊗ n}` on pulled-back sections, computed by
pulling back first along `f` and then along `g`. -/
private theorem mapTensorPowIso_comp_hom_app (g : Z ⟶ Y) (f : Y ⟶ X) (M : X.Modules) (n : ℕ)
    {U : X.Opens} (t : Γ(TauCeti.tensorPow M n, U)) :
    ((pullback (g ≫ f)).mapTensorPowIso M n).hom.app ((g ≫ f) ⁻¹ᵁ U)
        ((g ≫ f).pullbackSections _ U t) =
      (TauCeti.tensorPowMap ((pullbackComp g f).hom.app M) n).app ((g ≫ f) ⁻¹ᵁ U)
        (((pullback g).mapTensorPowIso _ n).hom.app (g ⁻¹ᵁ f ⁻¹ᵁ U)
          (g.pullbackSections _ (f ⁻¹ᵁ U) (((pullback f).mapTensorPowIso M n).hom.app (f ⁻¹ᵁ U)
            (f.pullbackSections _ U t)))) := by
  have h := NatTrans.app_tensorPow_comp_mapTensorPowIso_hom (pullbackComp g f).hom M n
  rw [Functor.mapTensorPowIso_comp, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at h
  -- The pullback of `t` along `g ≫ f` is the iterated pullback, and pullback along `g` is natural.
  have h₂ : ((pullbackComp g f).hom.app _).app ((g ≫ f) ⁻¹ᵁ U) (g.pullbackSections _ (f ⁻¹ᵁ U)
      (f.pullbackSections _ U t)) = (g ≫ f).pullbackSections (TauCeti.tensorPow M n) U t :=
    (congrArg _ (pullbackSections_comp f _ U g t).symm).trans
      (Iso.modules_inv_hom_id_app_apply ((pullbackComp g f).app _) _ _)
  rw [← h₂, ← pullbackSections_naturality]
  exact congr(($h).app (g ⁻¹ᵁ f ⁻¹ᵁ U) (g.pullbackSections _ _ (f.pullbackSections _ U t)))

/-- **Extension of Frobenius powers of sections from a closed subscheme.** Let `p = 0` on `X`, let
`i : Y ⟶ X` be a closed immersion with ideal sheaf `J`, `M` a line bundle on `X` and `s` a section
of `i^* M`. Let `K` be an ideal sheaf with `J ^ n ≤ K ≤ J` and let `n ≤ p ^ e`. If
`H¹(X, M^{⊗ p ^ e} ⊗ K) = 0`, then the `p ^ e`-th power of `s` is the pullback of a section of
`M^{⊗ p ^ e}`. -/
theorem exists_pullbackSections_eq_tensorPowSection_of_cohomology (i : Y ⟶ X) [IsClosedImmersion i]
    {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {K : X.IdealSheafData} (hK : K ≤ i.ker)
    {n e : ℕ} (hi : i.ker ^ n ≤ K) (hn : n ≤ p ^ e) {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (h : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.tensorPow M (p ^ e) ⊗ K.sheaf) 1))
    (s : Γ((pullback i).obj M, ⊤)) :
    ∃ t : Γ(TauCeti.tensorPow M (p ^ e), ⊤),
      ((pullback i).mapTensorPowIso M (p ^ e)).hom.app ⊤ (i.pullbackSections _ ⊤ t) =
        tensorPowSection s (p ^ e) := by
  -- Factor `i` as a thickening `j : Y ⟶ V(K)` followed by the inclusion `f` of `V(K)`.
  let f := K.subschemeι
  obtain ⟨j, rfl⟩ : ∃ j : Y ⟶ K.subscheme, j ≫ f = i :=
    ⟨_, IsClosedImmersion.lift_fac f i (K.ker_subschemeι.trans_le hK)⟩
  have : IsClosedImmersion j := .of_comp_isClosedImmersion j f
  let c := (pullbackComp j f).app M
  let φ := (pullback f).mapTensorPowIso M (p ^ e)
  -- The power of `s` extends to a section `t'` over `V(K)`, which lifts to a section `t` over `X`.
  obtain ⟨t', ht'⟩ := j.exists_pullbackSections_eq_tensorPowSection (natCast_eq_zero_of_hom f hX)
    (ker_pow_eq_bot_of_ker_comp_pow_le j f (hi.trans K.ker_subschemeι.ge)) hn
    (M := (pullback f).obj M) (U := ⊤) (c.inv.app ⊤ s)
  obtain ⟨t, ht⟩ := K.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree X).obj
      ⟨TauCeti.tensorPow M (p ^ e), inferInstance⟩) h (φ.inv.app ⊤ t')
  have ht : φ.hom.app ⊤ (f.pullbackSections _ ⊤ t) = t' :=
    (congrArg (φ.hom.app ⊤) ((f.pullbackSectionsLE_top _ t).symm.trans ht)).trans
      (Iso.modules_inv_hom_id_app_apply φ ⊤ t')
  have hs : c.hom.app ⊤ (c.inv.app ⊤ s) = s := Iso.modules_inv_hom_id_app_apply c ⊤ s
  refine ⟨t, (mapTensorPowIso_comp_hom_app j f M _ t).trans ?_⟩
  refine (congrArg _ ((congrArg _ (congrArg _ ht)).trans ht')).trans ?_
  exact (tensorPowMap_app_tensorPowSection _ _ _).trans (congrArg (tensorPowSection · _) hs)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i] {p : ℕ} [Fact p.Prime]
  (hX : (p : Γ(X, ⊤)) = 0) {a : LineBundleClass X}

include hX

/-- If the restriction of a line-bundle class `a` along a closed immersion whose ideal sheaf `J`
satisfies `J ^ n = 0` is globally generated, then so is `a ^ (p ^ e)` for `n ≤ p ^ e`, in
characteristic `p`. -/
theorem IsGloballyGenerated.pow_of_pullback {n e : ℕ} (hi : i.ker ^ n = 0) (hn : n ≤ p ^ e)
    (h : (LineBundleClass.pullback i a).IsGloballyGenerated) : (a ^ p ^ e).IsGloballyGenerated := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, isGloballyGenerated_mk_iff] at h
  rw [← mk_objTensorPow, isGloballyGenerated_mk_iff]
  refine InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦ ?_
  have := isThickening_of_isNilpotent_ker i ⟨n, hi⟩
  obtain ⟨y, rfl⟩ := i.surjective x
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp h y
  obtain ⟨t, ht⟩ := i.exists_pullbackSections_eq_tensorPowSection hX hi hn (M := L.obj) (U := ⊤) s
  exact ⟨t, (Scheme.Hom.preimage_nonvanishingLocus_eq_of_mapTensorPowIso_hom_app_eq
    (Nat.pow_pos (Fact.out : p.Prime).pos) ht).ge hs⟩

/-- **Semiampleness is insensitive to nilpotents in characteristic `p`.** Along a closed immersion
with nilpotent ideal sheaf into a scheme over `𝔽_p`, a line-bundle class is semiample exactly when
its restriction is. -/
theorem isSemiample_pullback_iff_of_isNilpotent_ker (hi : IsNilpotent i.ker) :
    (pullback i a).IsSemiample ↔ a.IsSemiample := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback i⟩
  obtain ⟨m, hm, h⟩ := isSemiample_iff.mp h
  obtain ⟨n, hn⟩ := hi
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine isSemiample_iff.mpr ⟨m * p ^ n, Nat.mul_pos hm (Nat.pow_pos hp), ?_⟩
  rw [pow_mul]
  exact IsGloballyGenerated.pow_of_pullback i hX hn (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    (by rwa [pullback_pow])

end TauCeti.AlgebraicGeometry.LineBundleClass
