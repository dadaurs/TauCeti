/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.NullSequence.Families
public import TauCeti.Condensed.Light.ProductCoordinates

import TauCeti.Condensed.Light.Basic
import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# Families of null sequences in the countable product of discrete coefficients

Let `P = ∏_ℕ R` be the countable product of discrete copies of `R`, in light condensed modules. A
family of null sequences in `P` parametrized by a light profinite set `S` is a double sequence of
locally constant functions `c m k` on `S`, where `m` is the coordinate and `k` the index in the
sequence, such that for each `m` the functions `c m k` vanish for `k` large enough. We make this
explicit for the sections over `S` of the internal Hom out of `nullSeq R`: they are determined by
their coordinates (`TauCeti.nullFamily_lightPiCoord_ext`), and every double sequence as above occurs
(`TauCeti.exists_nullFamily_lightPiCoord_eq`).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory LightCondensed Opposite
  LightProfinite

namespace TauCeti

variable {R : Type u} [CommRing R] {S T : LightProfinite.{u}}

local notation "P" => piObj (β := ℕ) fun _ ↦
  Functor.obj (LightCondMod.LocallyConstant.functor R) (ModuleCat.of R R)

/-- The coordinates of a sum. -/
lemma lightPiCoord_add_apply (m : ℕ) (a b : (P).obj.obj (op S)) (s : S) :
    lightPiCoord m (a + b) s = lightPiCoord m a s + lightPiCoord m b s := by
  rw [map_add, add_apply]

/-- A family of null sequences in the product has coordinates vanishing at infinity. -/
@[simp]
lemma lightPiCoord_nullFamily_sequenceInfty (x : ((ihom (nullSeq R)).obj P).obj.obj (op S))
    (m : ℕ) (s : S) : lightPiCoord m (nullFamily x) (prodMk sequenceInfty s) = 0 := by
  have h := lightPiCoord_map (R := R) (inftyPoint ▷ S) m (nullFamily x) (prodMk PUnit.unit s)
  rw [map_inftyPoint_nullFamily, map_zero, whiskerRight_prodMk, inftyPoint_apply] at h
  exact h.symm

/-- Families of null sequences in the product with the same coordinates are equal. -/
lemma nullFamily_lightPiCoord_ext {x y : ((ihom (nullSeq R)).obj P).obj.obj (op S)}
    (h : ∀ m k s, lightPiCoord m (nullFamily x) (prodMk (sequencePoint k) s) =
      lightPiCoord m (nullFamily y) (prodMk (sequencePoint k) s)) : x = y := by
  refine nullFamily_injective (lightPiCoord_ext fun m p ↦ ?_)
  induction p using prodMk_induction with | h k s
  induction k using liftedSequence_cases with
  | hpoint k => exact h m k s
  | hinfty => rw [lightPiCoord_nullFamily_sequenceInfty, lightPiCoord_nullFamily_sequenceInfty]

/-- A finite sequence of locally constant functions on `S`, continued by zero, is a locally constant
function on `ℕ∪{∞} × S`. -/
private lemma exists_locallyConstant_eq (c : ℕ → LocallyConstant S R) (K : ℕ)
    (hc : ∀ k, K ≤ k → c k = 0) : ∃ f : LocallyConstant (liftedSequence ⊗ S : LightProfinite.{u}) R,
      (∀ k s, f (prodMk (sequencePoint k) s) = c k s) ∧ ∀ s, f (prodMk sequenceInfty s) = 0 := by
  classical
  let f : LocallyConstant (liftedSequence ⊗ S : LightProfinite.{u}) R := ∑ j ∈ Finset.range K,
    (LocallyConstant.charFn R (isClopen_singleton_sequencePoint j)).comap
      (fst liftedSequence S).hom.hom * (c j).comap (snd liftedSequence S).hom.hom
  have hf (t : liftedSequence.{u}) (s : S) : f (prodMk t s) =
      ∑ j ∈ Finset.range K, if t = sequencePoint j then c j s else 0 := by
    have h (j : ℕ) : ((LocallyConstant.charFn R (isClopen_singleton_sequencePoint.{u} j)).comap
        (fst liftedSequence S).hom.hom * (c j).comap (snd liftedSequence S).hom.hom)
          (prodMk t s) = if t = sequencePoint j then c j s else 0 := by
      rw [mul_apply]
      refine (congrArg (· * c j s) ((congrFun (LocallyConstant.coe_charFn R
        (isClopen_singleton_sequencePoint j)) t).trans
        (Set.indicator_apply _ _ _))).trans ?_
      simp
    simp only [f, sum_apply, h]
  refine ⟨f, fun k s ↦ ?_, fun s ↦ ?_⟩
  · rw [hf]
    by_cases hk : k < K
    · simp [sequencePoint_inj, hk]
    · simp [sequencePoint_inj, hk, hc k (not_lt.1 hk)]
  · simp [hf]

/-- **Every double sequence is a family of null sequences in the product**: a double sequence
`c m k` of locally constant functions on `S`, such that for each coordinate `m` almost all `c m k`
vanish, is the family of coordinates of a section of the internal Hom out of the null-sequence
module. -/
lemma exists_nullFamily_lightPiCoord_eq (c : ℕ → ℕ → LocallyConstant S R)
    (hc : ∀ m, ∃ K, ∀ k, K ≤ k → c m k = 0) :
    ∃ x : ((ihom (nullSeq R)).obj P).obj.obj (op S),
      ∀ m k s, lightPiCoord m (nullFamily x) (prodMk (sequencePoint k) s) = c m k s := by
  choose K hK using hc
  choose f hf hf₀ using fun m ↦ exists_locallyConstant_eq (c m) (K m) (hK m)
  obtain ⟨a, ha⟩ := exists_lightPiCoord_eq f
  obtain ⟨x, rfl⟩ := exists_nullFamily_eq a (lightPiCoord_ext fun m p ↦ by
    induction p using prodMk_induction with | h t s
    rw [lightPiCoord_map, whiskerRight_prodMk, inftyPoint_apply, ha, hf₀, map_zero]
    rfl)
  exact ⟨x, fun m k s ↦ by rw [ha, hf]⟩

end TauCeti
