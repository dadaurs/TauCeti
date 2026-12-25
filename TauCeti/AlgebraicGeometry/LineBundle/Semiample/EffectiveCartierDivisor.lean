/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.Ample.Semiample
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineCoverProjectivity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Radical
import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Pointwise

/-!
# Semiample line bundles from their restriction to an effective divisor

Let `X` be proper over a Noetherian ring in which the prime `p` vanishes, for instance projective
over a field of characteristic `p`. Let `L` and `A` be line bundles on `X`, with `A` ample, and `D`
an effective Cartier divisor with `L^{⊗ N} ≅ A ⊗ 𝒪(D)`. This file shows that `L` is semiample as
soon as its restriction to the reduced divisor `D_red` is. For `X` projective over a field and
`N > 0` this is a result of Keel; the proof here does not use the contraction defined by `L`.

A section of a positive power of `L` on `D_red`, or on any closed subscheme `Z` containing `D_red`,
then extends to `X` after replacing it by its `p ^ e`-th power for a large `e`. The power of `L`
must be positive: on `ℙ¹` over a field, let `D` consist of two rational points, `L = 𝒪(3)`,
`A = 𝒪(1)` and `N = 1`. The function on `D` with the values `0` and `1` is a section of `L^{⊗ 0}`
none of whose powers extends to `ℙ¹`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.of_pullback_of_pow_eq_mul_inv`: `L` is
  semiample if its restriction to `D_red` is.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.
  eventually_exists_pullbackSections_eq_tensorPowSection`: the extension of `s ^ (p ^ e)`, for
  `e` large, from closed subschemes containing `D_red`.

The divisor `D` is given by its ideal sheaf `I`, whose class in the Picard group is that of
`𝒪(-D)`, and `D_red` is the closed subscheme of `I.radical`.

## Proof

The restriction of `L` to every multiple `kD` is semiample, because `p = 0` on `X`. The main point
is that `H^q(X, L^{⊗ n}(-kD)) = 0` for `q > 0`, large `k` and all `n ≥ N k`. As
`A ≅ L^{⊗ N}(-D)`, the restriction of `L^{⊗ n}(-kD)` to `D` is that of
`A^{⊗ k} ⊗ L^{⊗ (n - N k)}`, so its cohomology vanishes for large `k` uniformly in `n`, by uniform
Serre vanishing on `D`. The sequences
`0 ⟶ L^{⊗ n}(-(k + 1)D) ⟶ L^{⊗ n}(-kD) ⟶ L^{⊗ n}(-kD)|_D ⟶ 0` reduce the claim to a larger `k`,
for which it is Serre vanishing on `X`. So sections of large powers of `L` on `kD` extend to `X`,
and `L` is semiample along `D`. Away from `D`, multiply sections of `L ⊗ A^{⊗ j}` by the `j`-th
power of the canonical section of `𝒪(D)`.

Once `L` is semiample, uniform Serre vanishing on `X` gives the vanishing of
`H¹(X, J ⊗ L^{⊗ n}(-kD))` for the ideal sheaf `J` of `Z`, and with it the extension of sections.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. (2) 149 (1999), 253–286, Proposition 1.6.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 8, where Keel's results give the semiampleness of a line bundle.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}} {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)

/-! ### Vanishing for twists by multiples of the divisor -/

include hI in
/-- Let `I` be the ideal sheaf of an effective Cartier divisor `D`. The cohomology of a line bundle
`P` vanishes in a degree in which that of `P|_D` and of `P(-D)` does. -/
private theorem subsingleton_cohomology_of_tensorProduct {P : InvertibleSheaf X} {q : ℕ}
    (hD : Subsingleton (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj P).obj q))
    (h : Subsingleton (Cohomology (P.tensorProduct hI.toInvertibleSheaf).obj q)) :
    Subsingleton (Cohomology P.obj q) := by
  have h₃ := (I.subsingleton_cohomology_tensor_pushforwardSubscheme_iff
    ((InvertibleSheaf.toFiniteLocallyFree X).obj P) q).mpr
      (by rwa [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj])
  exact (subsingleton_cohomology_congr (ρ_ P.obj) q).mp
    (subsingleton_cohomology_X₂ (I.shortExact_tensor_toPushforwardSubscheme P.obj) q
      ((hI.subsingleton_cohomology_tensor_sheaf_iff P q).mp h) h₃)

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
  {a l : LineBundleClass X} (ha : a.IsAmple) {N : ℕ}

include f ha in
/-- Serre vanishing for the finitely many sheaves of class `l ^ c` with `c < C`. -/
private theorem IsAmple.eventually_subsingleton_cohomology_of_lt (C : ℕ) :
    ∀ᶠ k in Filter.atTop, ∀ c < C, ∀ P : InvertibleSheaf X, LineBundleClass.mk P = a ^ k * l ^ c →
      ∀ q > 0, Subsingleton (Cohomology P.obj q) := by
  obtain ⟨L, rfl⟩ := mk_surjective l
  have h (c : Fin C) := by
    have := (L.objTensorPow c).isQuasicoherent_obj
    have := (L.objTensorPow c).isFiniteType_obj
    exact ha.eventually_subsingleton_cohomology_tensor_of_isSemiample f isSemiample_one
      (L.objTensorPow c).obj
  filter_upwards [Filter.eventually_all.mpr h] with k hk c hc P hP q hq
  let K := (L.objTensorPow c).dual ⊗ P
  obtain ⟨e⟩ : Nonempty (P.obj ≅ (L.objTensorPow c ⊗ K).obj) := mk_eq_mk_iff.mp (by
    rw [mk_tensorObj, mk_tensorObj, ← inv_mk, mul_inv_cancel_left])
  refine (subsingleton_cohomology_congr e q).mpr (hk ⟨c, hc⟩ 0 K ?_ q hq)
  rw [mk_tensorObj, ← inv_mk, hP, mk_objTensorPow, inv_mul_eq_iff_eq_mul, pow_zero, mul_one,
    mul_comm]

variable (h : l ^ N = a * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹)

include h in
/-- For `n ≥ N k`, the class of `L^{⊗ n}(-kD)` is that of `A^{⊗ k} ⊗ L^{⊗ (n - N k)}`. -/
private theorem pow_mul_mk_toInvertibleSheaf_pow {k n : ℕ} (hn : N * k ≤ n) :
    l ^ n * mk hI.toInvertibleSheaf ^ k = a ^ k * l ^ (n - N * k) := by
  rw [← eq_mul_inv_iff_mul_eq.mp h, mul_pow, ← pow_mul, mul_right_comm, ← pow_add,
    Nat.add_sub_cancel' hn]

include f ha h in
/-- If `L^{⊗ N} ≅ A ⊗ 𝒪(D)` and `L|_D` is semiample, then `H^q(X, L^{⊗ n}(-kD)) = 0` for `q > 0`,
all large `k` and all `n ≥ N k`. -/
private theorem IsAmple.eventually_subsingleton_cohomology_of_pow_eq_mul_inv
    (hl : (LineBundleClass.pullback I.subschemeι l).IsSemiample) :
    ∀ᶠ k in Filter.atTop, ∀ n ≥ N * k, ∀ P : InvertibleSheaf X,
      LineBundleClass.mk P = l ^ n * LineBundleClass.mk hI.toInvertibleSheaf ^ k →
        ∀ q > 0, Subsingleton (Cohomology P.obj q) := by
  have hD := (ha.pullback I.subschemeι).eventually_subsingleton_cohomology_tensor_of_isSemiample
    (I.subschemeι ≫ f) hl (𝟙_ _)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    (hD.and (ha.eventually_subsingleton_cohomology_of_lt f (l := l) N))
  refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk n hn ↦ ?_⟩
  -- The vanishing holds for some `K ≥ k` with `N K ≤ n`, by Serre vanishing on `X`.
  obtain ⟨K, hkK, hKn, hK⟩ : ∃ K ≥ k, N * K ≤ n ∧ ∀ P : InvertibleSheaf X,
      LineBundleClass.mk P = l ^ n * LineBundleClass.mk hI.toInvertibleSheaf ^ K →
        ∀ q > 0, Subsingleton (Cohomology P.obj q) := by
    obtain rfl | hN := N.eq_zero_or_pos
    · obtain ⟨K, hK, hkK⟩ := ((ha.eventually_subsingleton_cohomology_of_lt f (l := l) (n + 1)).and
        (Filter.eventually_ge_atTop k)).exists
      refine ⟨K, hkK, by simp, fun P hP ↦ hK n n.lt_succ_self P ?_⟩
      rw [hP, pow_mul_mk_toInvertibleSheaf_pow hI h (by simp), zero_mul, Nat.sub_zero]
    · have hkn : k ≤ n / N := (Nat.le_div_iff_mul_le hN).mpr (by rwa [mul_comm])
      refine ⟨n / N, hkn, n.mul_div_le N, fun P hP ↦ (hk₀ _ (hk.trans hkn)).2 _
        (?_ : n - N * (n / N) < N) P ?_⟩
      · rw [← Nat.mod_eq_sub_mul_div]
        exact n.mod_lt hN
      · rw [hP, pow_mul_mk_toInvertibleSheaf_pow hI h (n.mul_div_le N)]
  -- Descend from `K` to `k` by the restriction sequences to `D`.
  clear hn
  induction hkK using Nat.decreasingInduction with
  | self => exact hK
  | of_succ k hkK ih =>
    intro P hP q hq
    refine subsingleton_cohomology_of_tensorProduct hI ?_
      (ih (hk.trans k.le_succ) (P.tensorProduct hI.toInvertibleSheaf) ?_ q hq)
    · refine (subsingleton_cohomology_congr (λ_ _) q).mp ((hk₀ k hk).1 (n - N * k)
        ((InvertibleSheaf.pullback I.subschemeι).obj P) ?_ q hq)
      rw [← pullback_mk, hP, pow_mul_mk_toInvertibleSheaf_pow hI h
        ((Nat.mul_le_mul_left N hkK.le).trans hKn), pullback_mul, pullback_pow, pullback_pow]
    · rw [mk_tensorProduct, hP, pow_succ, mul_assoc]

/-! ### Semiampleness -/

/-- In characteristic `p`, a class on a Noetherian scheme is semiample on `V(K)` if it is semiample
on the reduced closed subscheme with the same points. -/
private theorem isSemiample_pullback_subschemeι_of_radical [IsNoetherian X] {p : ℕ}
    [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {K : X.IdealSheafData}
    (hl : (LineBundleClass.pullback K.radical.subschemeι l).IsSemiample) :
    (LineBundleClass.pullback K.subschemeι l).IsSemiample := by
  let j := Scheme.IdealSheafData.inclusion K.le_radical
  obtain ⟨n, hn⟩ := Scheme.IdealSheafData.exists_pow_le_of_le_radical_of_fg (le_refl K.radical)
    fun U ↦ (IsLocallyNoetherian.component_noetherian U).noetherian _
  have hj : IsNilpotent j.ker := ⟨n, j.ker_pow_eq_bot_of_ker_comp_pow_le K.subschemeι (by
    rwa [K.inclusion_subschemeι, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι])⟩
  rwa [← isSemiample_pullback_iff_of_isNilpotent_ker j
    (Scheme.natCast_eq_zero_of_hom K.subschemeι hX) hj, pullback_comp,
    Scheme.IdealSheafData.inclusion_subschemeι]

variable {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

include f ha h hX in
/-- **Semiampleness from an effective divisor.** Let `X` be proper over a Noetherian ring, with
`p = 0` on `X`, let `a` be an ample class and `I` the ideal sheaf of an effective Cartier divisor
`D`. If `l ^ N = a * [𝒪(D)]` and the restriction of `l` to `D_red` is semiample, then `l` is
semiample. -/
theorem IsSemiample.of_pullback_of_pow_eq_mul_inv
    (hl : (LineBundleClass.pullback I.radical.subschemeι l).IsSemiample) : l.IsSemiample := by
  have := ha.compactSpace
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := { }
  refine isSemiample_iff_forall_exists_mem_nonvanishingLocus.mpr fun x ↦ ?_
  by_cases hx : x ∈ I.support
  · -- Choose `k` such that sections of large powers of `l` on `V(I ^ k)` extend to `X`.
    obtain ⟨k, hk, hk₀⟩ := ((ha.eventually_subsingleton_cohomology_of_pow_eq_mul_inv hI f h
      (isSemiample_pullback_subschemeι_of_radical hX hl)).and
        (Filter.eventually_ne_atTop 0)).exists
    let i := (I ^ k).subschemeι
    obtain ⟨m, hm, hgen⟩ := (isSemiample_pullback_subschemeι_of_radical hX (K := I ^ k)
      (by rwa [I.radical_pow hk₀])).exists_pos_isGloballyGenerated_pow_mul
    let n := m * (N * k + 1)
    obtain ⟨M, hM⟩ := mk_surjective (l ^ n)
    obtain ⟨y, rfl⟩ : x ∈ Set.range i := by
      rwa [(I ^ k).range_subschemeι, I.support_pow k hk₀]
    have hgen := hgen (N * k + 1)
    rw [← pullback_pow, ← hM, pullback_mk, isGloballyGenerated_mk_iff] at hgen
    obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen y
    have hcoh := (TauCeti.isEffectiveCartier_pow hI k).subsingleton_cohomology_tensor_sheaf_iff M 1
      |>.mp (hk n ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hm)) _
        (by rw [mk_tensorProduct, hM, mk_toInvertibleSheaf_pow]) 1 one_pos)
    obtain ⟨t, ht⟩ := i.exists_preimage_nonvanishingLocus_eq_of_surjective_pullbackSectionsLE M
      ((I ^ k).surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
        ((InvertibleSheaf.toFiniteLocallyFree X).obj M) hcoh) s
    rw [← ht] at hs
    exact ⟨n, Nat.mul_pos hm (Nat.succ_pos _), M, hM, t, hs⟩
  · -- Multiply a section of `L ⊗ A^{⊗ j}` by a power of the canonical section of `𝒪(D)`.
    obtain ⟨j, hj, hj₀⟩ := ((ha.eventually_isGloballyGenerated_mul_pow l).and
      (Filter.eventually_gt_atTop 0)).exists
    obtain ⟨B, hB, hgen⟩ := isGloballyGenerated_iff.mp hj
    obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen x
    let D := hI.toInvertibleSheaf.dual
    obtain ⟨t, ht⟩ := hI.exists_nonvanishingLocus_eq_support_compl D rfl
    obtain ⟨t', ht'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow (L₀ := D)
      (L := D.objTensorPow j) hj₀ (mk_objTensorPow D j) t
    refine ⟨N * j + 1, Nat.succ_pos _, B ⊗ D.objTensorPow j, ?_, tmulRight B.obj t' s,
      (nonvanishingLocus_tmulRight s t').ge ⟨hs, ht'.ge (ht.ge hx)⟩⟩
    rw [mk_tensorObj, hB, mk_objTensorPow, ← inv_mk, mul_assoc, ← mul_pow, ← h, ← pow_mul,
      pow_succ']

/-! ### Extension of sections -/

include f ha h hX in
/-- **Extension of Frobenius powers of sections.** Let `X` be proper over a Noetherian ring, with
`p = 0` on `X`, let `a` be an ample class and `I` the ideal sheaf of an effective Cartier divisor
`D`. Suppose that `l ^ N = a * [𝒪(D)]` and that the restriction of `l` to `D_red` is semiample. Let
`i : Z ⟶ X` be a closed immersion whose image contains `D`, for instance the inclusion of `D` or of
`D_red`, and `M` a line bundle of class `l ^ m` with `m > 0`. For every section `s` of `i^* M` and
all large `e`, the section `s ^ (p ^ e)` is the pullback of a section of `M^{⊗ p ^ e}`. -/
theorem IsSemiample.eventually_exists_pullbackSections_eq_tensorPowSection
    (hl : (LineBundleClass.pullback I.radical.subschemeι l).IsSemiample) {Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (hi : i.ker ≤ I.radical) {m : ℕ} (hm : 0 < m)
    {M : InvertibleSheaf X} (hM : mk M = l ^ m)
    (s : Γ((Scheme.Modules.pullback i).obj M.obj, ⊤)) :
    ∀ᶠ e in Filter.atTop, ∃ t : Γ(TauCeti.tensorPow M.obj (p ^ e), ⊤),
      ((Scheme.Modules.pullback i).mapTensorPowIso M.obj (p ^ e)).hom.app ⊤
        (i.pullbackSections _ ⊤ t) = tensorPowSection s (p ^ e) := by
  have := ha.compactSpace
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := { }
  -- With `J` the ideal sheaf of `Z`, fix `k` with `H¹(X, J ⊗ L^{⊗ n}(-kD)) = 0` for `n ≥ N k`.
  let J := i.ker
  obtain ⟨k, hk, hk₀⟩ := ((ha.eventually_subsingleton_cohomology_tensor_of_isSemiample f
    (hl.of_pullback_of_pow_eq_mul_inv hI f ha h hX) J.sheaf).and
      (Filter.eventually_ne_atTop 0)).exists
  obtain ⟨n, hn⟩ := Scheme.IdealSheafData.exists_pow_le_of_le_radical_of_fg
    (I := J * I ^ k) (J := J) (by
      rw [Scheme.IdealSheafData.radical_mul, I.radical_pow hk₀]
      exact le_inf J.le_radical hi)
    fun U ↦ (IsLocallyNoetherian.component_noetherian U).noetherian _
  have hp := tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt
  filter_upwards [hp.eventually_ge_atTop n, hp.eventually_ge_atTop (N * k)] with e hne hke
  refine i.exists_pullbackSections_eq_tensorPowSection_of_cohomology hX (K := J * I ^ k)
    (mul_le_of_le_one_right bot_le le_top) hn hne ?_ s
  -- `J ⊗ I ^ k` is `J * I ^ k`, as `I ^ k` is invertible.
  have hIk := TauCeti.isEffectiveCartier_pow hI k
  let Mq := M.objTensorPow (p ^ e)
  have := J.isIso_sheafMul hIk
  let φ : Mq.obj ⊗ (J * I ^ k).sheaf ≅ J.sheaf ⊗ (Mq.tensorProduct hIk.toInvertibleSheaf).obj :=
    whiskerLeftIso Mq.obj (asIso (Scheme.IdealSheafData.sheafMul J (I ^ k))).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso J.sheaf (whiskerLeftIso Mq.obj (eqToIso hIk.toInvertibleSheaf_obj.symm) ≪≫
        (Mq.tensorProductObjIso _).symm)
  refine (subsingleton_cohomology_congr φ 1).mpr (hk (m * p ^ e - N * k) _ ?_ 1 one_pos)
  rw [mk_tensorProduct, mk_objTensorPow, hM, ← pow_mul, mk_toInvertibleSheaf_pow hI,
    pow_mul_mk_toInvertibleSheaf_pow hI h (hke.trans (Nat.le_mul_of_pos_left _ hm))]

end TauCeti.AlgebraicGeometry.LineBundleClass
