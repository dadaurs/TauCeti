/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex

/-!
# Every object of an accessible quasicategory is compact at some cardinal

An object of a `κ`-accessible quasicategory is the colimit of a small diagram of `κ`-compact
objects. If `κ' ≥ κ` is a regular cardinal greater than the number of nondegenerate simplices of the
indexing simplicial set, then the object is `κ'`-compact, since `κ'`-small colimits of `κ'`-compact
objects are `κ'`-compact (`SSet.IsAccessible.exists_isCardinalCompact`). For a small family of
objects one cardinal suffices (`SSet.IsAccessible.exists_forall_isCardinalCompact`).

## References

* J. Lurie, *Higher Topos Theory*, Remark 5.4.2.13 and Corollary 5.3.4.15.
-/

public section

open CategoryTheory Limits Simplicial

universe w u v

namespace SSet

variable (C : SSet.{u}) [Quasicategory C] [IsAccessible.{w} C]

/-- Every vertex of an accessible quasicategory is `κ`-compact for some regular cardinal `κ`, which
can be chosen above a given cardinal. -/
theorem IsAccessible.exists_isCardinalCompact (x : C _⦋0⦌) (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ ≤ κ ∧ κ.IsRegular ∧ IsCardinalCompact x κ := by
  obtain ⟨κ, h⟩ := IsAccessible.exists_cardinal.{w} (C := C)
  obtain ⟨S, -, hS, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
  obtain ⟨K, _, _, p, hp, c, hc, ⟨i⟩⟩ :=
    (generatesUnderCardinalFilteredColimits_iff _ _).1 hg x
  obtain ⟨c', hc', rfl⟩ := hc.exists_π_app_eq i.symm
  have : Small.{w} K.N := small_of_injective
    (f := fun s : K.N ↦ (⟨s.dim, s.simplex⟩ : Σ n : ℕ, K _⦋n⦌)) fun s t h ↦
      (N.ext_iff _ _).2 (congrArg (fun z : Σ n : ℕ, K _⦋n⦌ ↦ SSet.S.mk z.2) h)
  let κ' : Cardinal.{w} := Order.succ (Cardinal.mk (Shrink.{w} K.N) ⊔ κ ⊔ μ)
  have hκ' : κ ≤ κ' := (le_sup_right.trans le_sup_left).trans (Order.le_succ _)
  have : Fact κ'.IsRegular := ⟨Cardinal.isRegular_succ
    ((IsCardinalAccessible.isRegular (C := C) (κ := κ)).aleph0_le.trans
      (le_sup_right.trans le_sup_left))⟩
  have hK : HasCardinalLT K.N κ' := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{w} K.N), hasCardinalLT_iff_cardinal_mk_lt]
    exact Order.lt_succ_of_le (le_sup_left.trans le_sup_left)
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C) (κ := κ)
  have := HasCardinalFilteredColimits.of_le C hκ'
  refine ⟨κ', le_sup_right.trans (Order.le_succ _), Fact.out, .of_isColimit hK (fun k ↦ ?_) hc'⟩
  have := hS _ (hp k)
  exact .of_le _ hκ'

/-- The members of a small family of vertices of an accessible quasicategory are `κ`-compact for a
common regular cardinal `κ`, which can be chosen above a given cardinal. -/
theorem IsAccessible.exists_forall_isCardinalCompact {ι : Type v} [Small.{w} ι] (x : ι → C _⦋0⦌)
    (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ ≤ κ ∧ κ.IsRegular ∧ ∀ i, IsCardinalCompact (x i) κ := by
  choose κ _ _ hκ₃ using fun i ↦ exists_isCardinalCompact C (x i) μ
  let f : Shrink.{w} ι → Cardinal.{w} := fun i ↦ κ ((equivShrink ι).symm i)
  refine ⟨Order.succ (iSup f ⊔ μ ⊔ Cardinal.aleph0), ?_, Cardinal.isRegular_succ le_sup_right,
    fun i ↦ ?_⟩
  · exact (le_sup_right.trans le_sup_left).trans (Order.le_succ _)
  · have := hκ₃ i
    refine .of_le (κ := κ i) _ (le_trans ?_ (Order.le_succ _))
    refine le_trans ?_ (le_sup_left.trans le_sup_left)
    have h := le_ciSup (f := f) Cardinal.bddAbove_of_small (equivShrink ι i)
    simpa only [f, Equiv.symm_apply_apply] using h

end SSet
