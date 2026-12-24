/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic

/-!
# The augmented base locus of a line bundle

The augmented base locus `B₊(L)` of a line bundle `L` is a closed subset of the scheme that measures
the failure of ampleness: a point lies outside it if some positive power of `L` is the tensor
product of an ample line bundle and a line bundle with a global section that does not vanish at that
point. It is empty exactly when `L` is ample, and it contains the stable base locus of `L`. In
characteristic `p`, a line bundle on a scheme proper over a Noetherian ring is semiample as soon as
its restriction to the augmented base locus is; this is proved in
`TauCeti.AlgebraicGeometry.LineBundle.Semiample.AugmentedBaseLocus`.

No scheme structure is put on `B₊(L)`, and `X` need not be projective.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.augmentedBaseLocus`: the augmented base locus of a
  line-bundle class, as a set of points.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.isClosed_augmentedBaseLocus`: it is closed.
* `TauCeti.AlgebraicGeometry.LineBundleClass.augmentedBaseLocus_pullback_subset`: it shrinks under
  restriction to a closed subscheme.
* `TauCeti.AlgebraicGeometry.LineBundleClass.augmentedBaseLocus_eq_empty_iff`: it is empty exactly
  for ample classes.
* `TauCeti.AlgebraicGeometry.LineBundleClass.
  exists_mem_nonvanishingLocus_of_notMem_augmentedBaseLocus`: it contains the stable base locus.

## References

* P. Cascini, J. McKernan and M. Mustaţă, *The augmented base locus in positive characteristic*,
  Proc. Edinb. Math. Soc. (2) 57 (2014), 79–87, Section 2.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X Y : Scheme.{u}}

/-- The **augmented base locus** `B₊(l)` of a line-bundle class `l` on `X`. A point `x` lies outside
`B₊(l)` when some positive power `l ^ N` is the product of an ample class and the class of a line
bundle with a global section that does not vanish at `x`. On a scheme projective over a field,
`B₊(l)` is the stable base locus of `l ^ m * a⁻¹` for any ample class `a` and all large `m`. -/
def augmentedBaseLocus (l : LineBundleClass X) : Set X :=
  {x | ¬ ∃ N > 0, ∃ M : InvertibleSheaf X, (l ^ N * (mk M)⁻¹).IsAmple ∧
    ∃ s : Γ(M.obj, ⊤), x ∈ M.obj.nonvanishingLocus s}

/-- The defining property of the augmented base locus. -/
theorem notMem_augmentedBaseLocus_iff {l : LineBundleClass X} {x : X} :
    x ∉ l.augmentedBaseLocus ↔ ∃ N > 0, ∃ M : InvertibleSheaf X,
      (l ^ N * (mk M)⁻¹).IsAmple ∧ ∃ s : Γ(M.obj, ⊤), x ∈ M.obj.nonvanishingLocus s :=
  Set.notMem_ofPred_iff.trans not_not

/-- The augmented base locus is closed. -/
theorem isClosed_augmentedBaseLocus (l : LineBundleClass X) : IsClosed l.augmentedBaseLocus := by
  refine ⟨isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
  obtain ⟨N, hN, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp hx
  exact ⟨M.obj.nonvanishingLocus s,
    fun y hy ↦ notMem_augmentedBaseLocus_iff.mpr ⟨N, hN, M, hM, s, hy⟩,
    (M.obj.nonvanishingLocus s).isOpen, hs⟩

/-- **Augmented base loci shrink under restriction.** For a closed immersion, or any affine
morphism, `f : Y ⟶ X`, the augmented base locus of `f^* l` lies over that of `l`. -/
theorem augmentedBaseLocus_pullback_subset (f : Y ⟶ X) [IsAffineHom f] (l : LineBundleClass X) :
    (pullback f l).augmentedBaseLocus ⊆ f ⁻¹' l.augmentedBaseLocus := by
  rw [← Set.compl_subset_compl]
  intro y hy
  obtain ⟨N, hN, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp hy
  refine notMem_augmentedBaseLocus_iff.mpr ⟨N, hN, (InvertibleSheaf.pullback f).obj M, ?_,
    f.pullbackSections M.obj ⊤ s, (f.nonvanishingLocus_pullbackSections s).ge hs⟩
  simpa only [pullback_mul, pullback_pow, pullback_inv, pullback_mk] using hM.pullback f

/-- **Multiplying by a power of a section.** Let `t` be a section of a line bundle `L` of class
`b * (a * [M]⁻¹) ^ k` with `k > 0`, and `s` a section of `M`. Then some line bundle of class
`b * a ^ k` has a section, namely `t ⊗ s ^ k`, whose nonvanishing locus is the intersection of those
of `t` and `s`. -/
theorem exists_nonvanishingLocus_eq_inf_of_mk_eq_mul_pow {a b : LineBundleClass X}
    {L M : InvertibleSheaf X} {k : ℕ} (hk : 0 < k) (hL : mk L = b * (a * (mk M)⁻¹) ^ k)
    {U : X.Opens} (t : Γ(L.obj, U)) (s : Γ(M.obj, U)) :
    ∃ (K : InvertibleSheaf X) (_ : mk K = b * a ^ k) (r : Γ(K.obj, U)),
      K.obj.nonvanishingLocus r = L.obj.nonvanishingLocus t ⊓ M.obj.nonvanishingLocus s := by
  obtain ⟨s', hs'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow
    (L := M.objTensorPow k) hk (mk_objTensorPow M k) s
  exact ⟨L ⊗ M.objTensorPow k,
    by rw [mk_tensorObj, hL, mk_objTensorPow, mul_assoc, ← mul_pow, inv_mul_cancel_right],
    Scheme.Modules.tmulRight L.obj s' t,
    (Scheme.Modules.nonvanishingLocus_tmulRight t s').trans (congrArg _ hs')⟩

/-- **The stable base locus lies in the augmented base locus.** At a point outside the augmented
base locus of `l`, some line bundle whose class is a positive power of `l` has a global section that
does not vanish. -/
theorem exists_mem_nonvanishingLocus_of_notMem_augmentedBaseLocus {l : LineBundleClass X} {x : X}
    (hx : x ∉ l.augmentedBaseLocus) :
    ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = l ^ n) (s : Γ(L.obj, ⊤)),
      x ∈ L.obj.nonvanishingLocus s := by
  obtain ⟨N, -, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp hx
  -- Multiply a section of `l * (l ^ N * [M]⁻¹) ^ j` by the `j`-th power of the section `s`.
  obtain ⟨j, hj, hj₀⟩ := ((hM.eventually_isGloballyGenerated_mul_pow l).and
    (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨L, hL, hgen⟩ := isGloballyGenerated_iff.mp hj
  obtain ⟨t, ht⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen x
  obtain ⟨K, hK, r, hr⟩ := exists_nonvanishingLocus_eq_inf_of_mk_eq_mul_pow hj₀ hL t s
  exact ⟨N * j + 1, Nat.succ_pos _, K, by rw [hK, ← pow_mul, pow_succ'], r, hr.ge ⟨ht, hs⟩⟩

/-- The augmented base locus of a class is empty exactly when the class is ample. -/
@[simp]
theorem augmentedBaseLocus_eq_empty_iff {l : LineBundleClass X} :
    l.augmentedBaseLocus = ∅ ↔ l.IsAmple := by
  refine ⟨fun h ↦ ⟨?_, fun x ↦ ?_⟩, fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x ↦
    notMem_augmentedBaseLocus_iff.mpr ⟨1, one_pos, 𝟙_ _, by simpa [mk_tensorUnit] using h, ?_⟩⟩
  · -- If `X` has a point, it carries an ample class.
    obtain _ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty X
    · infer_instance
    · obtain ⟨_, _, _, hM, _⟩ :=
        notMem_augmentedBaseLocus_iff.mp (Set.eq_empty_iff_forall_notMem.mp h x)
      exact hM.compactSpace
  · obtain ⟨N, hN, M, hM, s, hs⟩ :=
      notMem_augmentedBaseLocus_iff.mp (Set.eq_empty_iff_forall_notMem.mp h x)
    -- Multiply a section of a power of `l ^ N * [M]⁻¹` with affine nonvanishing locus by the same
    -- power of `s`.
    obtain ⟨k, hk, L, hL, t, ht, hLt⟩ := hM.exists_isAffineOpen_nonvanishingLocus x
    obtain ⟨K, hK, r, hr⟩ := exists_nonvanishingLocus_eq_inf_of_mk_eq_mul_pow (b := 1) hk
      (by rw [hL, one_mul]) t s
    exact ⟨N * k, Nat.mul_pos hN hk, K, by rw [hK, one_mul, pow_mul], r, hr.ge ⟨ht, hs⟩,
      hr ▸ hLt.inf_nonvanishingLocus le_top s⟩
  · obtain ⟨s, hs⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).mp
      (mk_tensorUnit X)
    exact ⟨s, hs.ge (TopologicalSpace.Opens.mem_top x)⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
