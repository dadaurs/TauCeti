/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Pointed.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The smash product of finite pointed sets

The smash product `⟨m⟩ ∧ ⟨n⟩ = ⟨m n⟩` is a functor `Fin_* × Fin_* ⥤ Fin_*`. An element of `⟨m n⟩`
other than the basepoint is a pair of elements `i` of `⟨m⟩` and `j` of `⟨n⟩` other than the
basepoints; we write `FinPointed.pair i j` for this element, with value the basepoint if `i` or `j`
is the basepoint. The smash product of two inert maps is inert.

This is the functor which makes a symmetric monoidal quasicategory into a commutative algebra
object: a functor `Fin_* ⟶ C^⊗` over `⟨n⟩ ∧ -` is a family of `n` functors over `Fin_*`.

## Main definitions

* `TauCeti.FinPointed.pair`: the map `⟨m⟩ × ⟨n⟩ → ⟨m⟩ ∧ ⟨n⟩`.
* `TauCeti.FinPointed.smash`: the functor.

## Main results

* `TauCeti.FinPointed.Hom.IsInert.smash_map`: smash products of inert maps are inert.

## References

* J. Lurie, *Higher Algebra*, Notation 2.2.5.1.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.FinPointed

variable {m n m' n' : FinPointed.{u}}

/-- The element `(i, j)` of the smash product `⟨m⟩ ∧ ⟨n⟩ = ⟨m n⟩`. It is the basepoint if `i` or `j`
is. -/
@[expose]
def pair {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) : Fin (m * n + 1) :=
  Fin.cases 0 (fun i ↦ Fin.cases 0 (fun j ↦ (finProdFinEquiv (i, j)).succ) j) i

@[simp]
lemma pair_zero_left {m n : ℕ} (j : Fin (n + 1)) : pair (0 : Fin (m + 1)) j = 0 :=
  (rfl)

@[simp]
lemma pair_zero_right {m n : ℕ} (i : Fin (m + 1)) : pair i (0 : Fin (n + 1)) = 0 := by
  induction i using Fin.cases <;> rfl

lemma pair_succ_succ {m n : ℕ} (i : Fin m) (j : Fin n) :
    pair i.succ j.succ = (finProdFinEquiv (i, j)).succ :=
  (rfl)

/-- A pair is the basepoint if and only if one of its entries is. -/
lemma pair_eq_zero_iff {m n : ℕ} {i : Fin (m + 1)} {j : Fin (n + 1)} :
    pair i j = 0 ↔ i = 0 ∨ j = 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [pair_succ_succ, Fin.succ_ne_zero]

/-- Every element of the smash product is a pair, and different from the basepoint if it is given by
elements different from the basepoints. -/
lemma exists_pair_eq {m n : ℕ} {k : Fin (m * n + 1)} (hk : k ≠ 0) :
    ∃ (i : Fin m) (j : Fin n), pair i.succ j.succ = k := by
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hk
  exact ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2, by
    rw [pair_succ_succ, Prod.mk.eta, Equiv.apply_symm_apply]⟩

/-- Pairs that are not the basepoint have equal entries if they are equal. -/
lemma pair_injective {m n : ℕ} {i i' : Fin (m + 1)} {j j' : Fin (n + 1)}
    (h : pair i j = pair i' j') (h₀ : pair i j ≠ 0) : i = i' ∧ j = j' := by
  have h₀' := h ▸ h₀
  rw [Ne, pair_eq_zero_iff, not_or] at h₀ h₀'
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 h₀.1
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h₀.2
  obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 h₀'.1
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 h₀'.2
  rw [pair_succ_succ, pair_succ_succ, Fin.succ_inj, finProdFinEquiv.injective.eq_iff,
    Prod.mk.injEq] at h
  exact ⟨congrArg _ h.1, congrArg _ h.2⟩

/-- Two pointed maps out of a smash product agree if they agree on pairs. -/
lemma smash_hom_ext {k : FinPointed.{u}} {f g : mk (m.len * n.len) ⟶ k}
    (h : ∀ (i : Fin (m.len + 1)) (j : Fin (n.len + 1)), f.toFun (pair i j) = g.toFun (pair i j)) :
    f = g := by
  ext x
  by_cases hx : x = 0
  · rw [hx, f.map_zero, g.map_zero]
  · obtain ⟨i, j, rfl⟩ := exists_pair_eq hx
    rw [h]

/-- The smash product of two pointed maps. -/
@[expose]
def smashMap (f : m ⟶ m') (g : n ⟶ n') : mk (m.len * n.len) ⟶ mk (m'.len * n'.len) where
  toFun x := Fin.cases 0 (fun x ↦ pair (f.toFun (finProdFinEquiv.symm x).1.succ)
    (g.toFun (finProdFinEquiv.symm x).2.succ)) x
  map_zero := rfl

@[simp]
lemma smashMap_toFun_pair (f : m ⟶ m') (g : n ⟶ n') (i : Fin (m.len + 1)) (j : Fin (n.len + 1)) :
    (smashMap f g).toFun (pair i j) = pair (f.toFun i) (g.toFun j) := by
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [pair_succ_succ]
      change pair (f.toFun (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1.succ)
        (g.toFun (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2.succ) = _
      rw [Equiv.symm_apply_apply]

/-- **The smash product** `Fin_* × Fin_* ⥤ Fin_*`, with `⟨m⟩ ∧ ⟨n⟩ = ⟨m n⟩`. -/
@[expose, simps obj]
def smash : FinPointed.{u} × FinPointed.{u} ⥤ FinPointed.{u} where
  obj x := mk (x.1.len * x.2.len)
  map f := smashMap f.1 f.2
  map_id x := smash_hom_ext fun i j ↦ by simp
  map_comp f g := smash_hom_ext fun i j ↦ by simp

@[simp]
lemma smash_map_toFun_pair {x y : FinPointed.{u} × FinPointed.{u}} (f : x ⟶ y)
    (i : Fin (x.1.len + 1)) (j : Fin (x.2.len + 1)) :
    (smash.map f).toFun (pair i j) = pair (f.1.toFun i) (f.2.toFun j) :=
  smashMap_toFun_pair _ _ _ _

/-- The smash product of two inert maps is inert. -/
lemma Hom.IsInert.smash_map {x y : FinPointed.{u} × FinPointed.{u}} {f : x ⟶ y}
    (h₁ : f.1.IsInert) (h₂ : f.2.IsInert) : (smash.map f).IsInert := by
  rw [Hom.isInert_iff]
  intro k hk
  obtain ⟨i, j, rfl⟩ := exists_pair_eq hk
  obtain ⟨i', hi', hi⟩ := h₁.existsUnique (Fin.succ_ne_zero i)
  obtain ⟨j', hj', hj⟩ := h₂.existsUnique (Fin.succ_ne_zero j)
  refine ⟨pair i' j', (smash_map_toFun_pair f i' j').trans (by rw [hi', hj']), fun z hz ↦ ?_⟩
  have hz₀ : z ≠ 0 := by
    rintro rfl
    rw [(smash.map f).map_zero] at hz
    exact hk hz.symm
  obtain ⟨a, b, rfl⟩ := exists_pair_eq hz₀
  obtain ⟨h, h'⟩ := pair_injective (hz.symm.trans (smash_map_toFun_pair f _ _)) hk
  rw [hi _ h.symm, hj _ h'.symm]

/-- If a smash product of two maps with nontrivial targets is inert, then so are the maps. -/
lemma Hom.IsInert.of_smash_map {x y : FinPointed.{u} × FinPointed.{u}} {f : x ⟶ y}
    (h : (smash.map f).IsInert) (h₁ : y.1.len ≠ 0) (h₂ : y.2.len ≠ 0) :
    f.1.IsInert ∧ f.2.IsInert := by
  have key (k : Fin (y.1.len + 1)) (l : Fin (y.2.len + 1)) (hk : k ≠ 0) (hl : l ≠ 0) :
      ∃ i j, f.1.toFun i = k ∧ f.2.toFun j = l ∧ (∀ i', f.1.toFun i' = k → i' = i) ∧
        ∀ j', f.2.toFun j' = l → j' = j := by
    have hkl : pair k l ≠ 0 := fun h₀ ↦ (pair_eq_zero_iff.1 h₀).elim hk hl
    obtain ⟨z, hz, hzu⟩ := h.existsUnique hkl
    have hz₀ : z ≠ 0 := by
      rintro rfl
      rw [(smash.map f).map_zero] at hz
      exact hkl hz.symm
    obtain ⟨a, b, rfl⟩ := exists_pair_eq hz₀
    obtain ⟨ha, hb⟩ := pair_injective (hz.symm.trans (smash_map_toFun_pair f _ _)) hkl
    refine ⟨a.succ, b.succ, ha.symm, hb.symm, fun i' hi' ↦ ?_, fun j' hj' ↦ ?_⟩
    · have hi := hzu (pair i' b.succ) ((smash_map_toFun_pair f _ _).trans (by rw [hi', ← hb]))
      exact (pair_injective hi.symm hz₀).1.symm
    · have hj := hzu (pair a.succ j') ((smash_map_toFun_pair f _ _).trans (by rw [hj', ← ha]))
      exact (pair_injective hj.symm hz₀).2.symm
  have h₁' : Fin.last y.1.len ≠ 0 := fun h ↦ h₁ (congrArg Fin.val h)
  have h₂' : Fin.last y.2.len ≠ 0 := fun h ↦ h₂ (congrArg Fin.val h)
  constructor
  · refine (Hom.isInert_iff _).2 fun k hk ↦ ?_
    obtain ⟨i, -, hi, -, hu, -⟩ := key k _ hk h₂'
    exact ⟨i, hi, hu⟩
  · refine (Hom.isInert_iff _).2 fun l hl ↦ ?_
    obtain ⟨-, j, -, hj, -, hu⟩ := key _ l h₁' hl
    exact ⟨j, hj, hu⟩

end TauCeti.FinPointed
