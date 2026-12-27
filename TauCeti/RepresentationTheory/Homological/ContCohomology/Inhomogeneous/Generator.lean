/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Basic

/-!
# Detecting continuous cocycles at a generator

When a positive-degree cochain vanishes with a specified first argument,
its differential there is a single twisted difference. For a topological
generator with dense nonnegative powers this detects all cocycles.
-/

public section

namespace TopRep

variable {k : Type*} [CommRing k] [TopologicalSpace k] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep k G}
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)

local notation "K" => continuousInhomogeneousCochains X hX

theorem continuousInhomogeneousCochains_d_cons_of_zero {n : ℕ}
    (f : C(Fin (n + 1) → G, X.V)) (s : G) (hs : ∀ g, f (Fin.cons s g) = 0)
    (x : G) (g : Fin n → G) :
    ((K).d (n + 1) (n + 2)).hom f (Fin.cons s (Fin.cons x g)) =
      X.ρ s (f (Fin.cons x g)) - f (Fin.cons (s * x) g) := by
  let t : Fin (n + 2) → G := Fin.cons s (Fin.cons x g)
  have h0 : Fin.contractNth 0 (· * ·) t = Fin.cons (s * x) g := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]; rfl
    | succ i =>
      rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
      simp [t]
  have h1 (j : Fin (n + 1)) : f (Fin.contractNth j.succ (· * ·) t) = 0 := by
    let u := Fin.contractNth j.succ (· * ·) t
    have hu : u 0 = s := Fin.contractNth_apply_of_lt _ _ _ _ (by simp)
    exact (congrArg f (show u = Fin.cons s (Fin.tail u) by
      rw [← hu, Fin.cons_self_tail])).trans (hs _)
  rw [continuousInhomogeneousCochains_d_apply hX (n + 1) f t, Fin.sum_univ_succ]
  simp only [h0, h1, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, zero_add,
    pow_one, neg_smul, one_smul]
  simp [t, sub_eq_add_neg]

theorem continuousCocycle_eq_zero_of_generator [T2Space X.V] {n : ℕ}
    (f : C(Fin (n + 1) → G, X.V)) (hf : (K).d (n + 1) (n + 2) f = 0)
    (s : G) (hd : DenseRange fun i : ℕ ↦ s ^ i) (hs : ∀ g, f (Fin.cons s g) = 0) : f = 0 := by
  have h (x : G) (g : Fin n → G) : X.ρ s (f (Fin.cons x g)) = f (Fin.cons (s * x) g) :=
    sub_eq_zero.mp ((continuousInhomogeneousCochains_d_cons_of_zero hX f s hs x g).symm.trans
      (DFunLike.congr_fun hf _))
  apply ContinuousMap.ext
  intro t
  let g := Fin.tail t
  have hz : (fun x : G ↦ f (Fin.cons x g)) = fun _ ↦ 0 := by
    refine hd.equalizer
      (f.continuous.comp (continuous_id.finCons (A := fun _ ↦ G) continuous_const))
      continuous_const ?_
    funext i
    change f (Fin.cons (s ^ i) g) = 0
    induction i with
    | zero =>
      have he := h 1 g
      rw [mul_one, hs] at he
      rw [pow_zero]
      have hh := congrArg (X.ρ s⁻¹) he
      change (X.ρ s⁻¹ * X.ρ s) (f (Fin.cons 1 g)) = X.ρ s⁻¹ 0 at hh
      rw [← map_mul, inv_mul_cancel, map_one, map_zero] at hh
      exact hh
    | succ i ih => rw [pow_succ', ← h, ih, map_zero]
  simpa [g] using congrFun hz (t 0)

end TopRep
