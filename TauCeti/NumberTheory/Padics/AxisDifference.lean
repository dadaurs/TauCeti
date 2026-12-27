/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.ForwardDifference

/-!
# Exactness of first differences along a p-adic coordinate

The invariants of integer translation in the first coordinate are precisely
the functions on the remaining coordinates. For discrete p-primary values,
the first difference in this coordinate is surjective.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {M : Type*} [TopologicalSpace M]

local notation "V" => Fin d → ℤ_[p]
local notation "W" => Fin (d + 1) → ℤ_[p]

theorem exists_tail_of_invariant [T2Space M] (f : C(W, M))
    (h : ∀ (x : ℤ_[p]) (y : V), f (Fin.cons (x + 1) y) = f (Fin.cons x y)) :
    ∃ g : C(V, M), ∀ z, g (Fin.tail z) = f z := by
  refine ⟨⟨fun y ↦ f (Fin.cons 0 y), f.continuous.comp
    (continuous_const.finCons (A := fun _ ↦ ℤ_[p]) continuous_id)⟩, fun z ↦ ?_⟩
  have H (y : V) : (fun x ↦ f (Fin.cons x y)) = (fun _ : ℤ_[p] ↦ f (Fin.cons 0 y)) := by
    apply denseRange_natCast.equalizer
      (f.continuous.comp (continuous_id.finCons (A := fun _ ↦ ℤ_[p]) continuous_const))
      continuous_const
    funext n
    change f (Fin.cons (n : ℤ_[p]) y) = f (Fin.cons 0 y)
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, h, ih]
  exact (congrFun (H (Fin.tail z)) (z 0)).symm.trans (congrArg f (Fin.cons_self_tail z))

theorem exists_axis_difference [AddCommGroup M] [DiscreteTopology M]
    (hp : ∀ m : M, ∃ e : ℕ, p ^ e • m = 0) (f : C(W, M)) :
    ∃ g : C(W, M), ∀ (x : ℤ_[p]) (y : V),
      g (Fin.cons (x + 1) y) - g (Fin.cons x y) = f (Fin.cons x y) := by
  let F : C((V) × ℤ_[p], M) := ⟨fun z ↦ f (Fin.cons z.2 z.1), f.continuous.comp
    (continuous_snd.finCons (A := fun _ ↦ ℤ_[p]) continuous_fst)⟩
  obtain ⟨G, hG⟩ := exists_forward_difference_family hp F
  refine ⟨⟨fun z ↦ G (Fin.tail z, z 0), G.continuous.comp
    ((continuous_pi fun i ↦ continuous_apply i.succ).prodMk (continuous_apply 0))⟩, ?_⟩
  intro x y
  simpa only [F, ContinuousMap.coe_mk, Fin.tail_cons, Fin.cons_zero] using hG y x

end PadicInt
