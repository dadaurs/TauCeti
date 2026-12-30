/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.CategoryTheory.Category.Pointed.FinSmash
import Mathlib.CategoryTheory.EqToHom

/-!
# The unit of the smash product of finite pointed sets

The functor `⟨1⟩ ∧ -` on finite pointed sets is equal to the identity: the underlying set of
`⟨1⟩ ∧ ⟨n⟩` is `⟨1 * n⟩`.

## Main results

* `TauCeti.FinPointed.sectR_smash`: the equality of functors.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.FinPointed

private lemma pair_one_val {n : ℕ} (j : Fin (n + 1)) : (pair (1 : Fin (1 + 1)) j).val = j.val := by
  induction j using Fin.cases with
  | zero => exact congrArg Fin.val (pair_zero_right _)
  | succ j =>
    have h : pair (1 : Fin (1 + 1)) j.succ = (finProdFinEquiv ((0 : Fin 1), j)).succ :=
      pair_succ_succ 0 j
    rw [h]
    simp [finProdFinEquiv]

private lemma eqToHom_toFun_val {m n : FinPointed.{u}} (h : m = n) (x : Fin (m.len + 1)) :
    ((eqToHom h).toFun x).val = x.val := by
  subst h
  rfl

/-- **The functor `⟨1⟩ ∧ -` is the identity.** -/
theorem sectR_smash : CategoryTheory.Prod.sectR (mk 1) FinPointed.{u} ⋙ smash = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun n ↦ congrArg mk (Nat.one_mul n.len)) fun m n f ↦ ?_
  refine smash_hom_ext (m := mk 1) fun i j ↦ Fin.ext ?_
  have hi : ∀ i : Fin (1 + 1), i = 0 ∨ i = 1 := by decide
  obtain h | h := hi i
  · obtain rfl : i = 0 := h
    rw [pair_zero_left]
    exact (congrArg Fin.val (Hom.map_zero _)).trans (congrArg Fin.val (Hom.map_zero _)).symm
  · obtain rfl : i = (1 : Fin (1 + 1)) := h
    refine (congrArg Fin.val (smash_map_toFun_pair (x := (mk 1, m)) (y := (mk 1, n)) (𝟙 _, f)
      (1 : Fin (1 + 1)) j)).trans ((pair_one_val _).trans ?_)
    refine .trans ?_ (eqToHom_toFun_val (congrArg mk (Nat.one_mul n.len)).symm _).symm
    refine congrArg (fun x ↦ (f.toFun x).val) (Fin.ext ?_)
    exact (pair_one_val j).symm.trans
      (eqToHom_toFun_val (congrArg mk (Nat.one_mul m.len)) _).symm

end TauCeti.FinPointed
