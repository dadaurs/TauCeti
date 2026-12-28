/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.Flat.Extensions

/-!
# Flat steps and cokernels of the filtration on a residue fibre

For the conjugate filtration on a residue fibre it suffices to check flatness on
the initial term and on the successive quotients. Finite extensions give flat
steps. Applying the same argument after killing a step and taking the exhaustive
union gives flat cokernels, as required for the divided Frobenius image test.
-/

public section

namespace TauCeti.Prismatic.Nygaard

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Flatness passes to the union because the entries of each finite relation
belong to a common step. -/
theorem flat_of_exhaustive_steps (N : ℕ → Submodule K V) (hmono : Monotone N)
    (hexh : ∀ x : V, ∃ n, x ∈ N n) (hflat : ∀ n, Module.Flat K (N n)) :
    Module.Flat K V := by
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro l f x hx
  choose k hk using fun i ↦ hexh (x i)
  let m := Finset.univ.sup k
  let y : Fin l → N m := fun i ↦ ⟨x i, hmono (Finset.le_sup (Finset.mem_univ i)) (hk i)⟩
  have hy : ∑ i, f i • y i = 0 := by
    apply (N m).injective_subtype
    rw [map_sum, map_zero]
    simp only [map_smul, Submodule.subtype_apply]
    exact hx
  obtain ⟨r, a, z, hz, ha⟩ := Module.Flat.iff_forall_isTrivialRelation.mp (hflat m) hy
  refine ⟨r, a, fun j ↦ (N m).subtype (z j), fun i ↦ ?_, ha⟩
  simpa only [map_sum, map_smul, Submodule.subtype_apply, y] using congrArg (N m).subtype (hz i)

private theorem flat_filtration_steps (N : ℕ → Submodule K V) (hmono : Monotone N)
    (hzero : Module.Flat K (N 0))
    (hgrades : ∀ n, Module.Flat K ((N (n + 1)) ⧸ (N n).comap (N (n + 1)).subtype)) :
    ∀ n, Module.Flat K (N n) := by
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih =>
    have h := hmono (Nat.le_succ n)
    let P := (N n).comap (N (n + 1)).subtype
    have hexact : Function.Exact (Submodule.inclusion h) P.mkQ := by
      rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_inclusion]
    have := hgrades n
    exact hexact.flat_of_injective_of_surjective (Submodule.inclusion_injective h)
      P.mkQ_surjective

private theorem flat_grade_map_mkQ {J L P : Submodule K V} (h : J ≤ L)
    (hflat : Module.Flat K (P ⧸ L.comap P.subtype)) :
    Module.Flat K (P.map J.mkQ ⧸ (L.map J.mkQ).comap (P.map J.mkQ).subtype) := by
  let U := (L.map J.mkQ).comap (P.map J.mkQ).subtype
  let q := U.mkQ.comp (J.mkQ.submoduleMap P)
  have hq : Function.Surjective q := U.mkQ_surjective.comp (J.mkQ.submoduleMap_surjective P)
  have hk : LinearMap.ker q = L.comap P.subtype := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change x.val ∈ (L.map J.mkQ).comap J.mkQ ↔ x.val ∈ L
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr h]
  exact Module.Flat.of_linearEquiv
    ((q.quotKerEquivOfSurjective hq).symm.trans (Submodule.quotEquivOfEq _ _ hk))

/-- An exhaustive increasing filtration with flat grades has flat steps, flat
ambient module and flat quotients by every step. In the conjugate filtration
the last assertion supplies flatness of the cokernels of the divided images. -/
theorem flat_steps_of_flat_grades (N : ℕ → Submodule K V) (hmono : Monotone N)
    (hexh : ∀ x : V, ∃ n, x ∈ N n) (hzero : Module.Flat K (N 0))
    (hgrades : ∀ n, Module.Flat K ((N (n + 1)) ⧸ (N n).comap (N (n + 1)).subtype)) :
    Module.Flat K V ∧ (∀ n, Module.Flat K (N n)) ∧ ∀ n, Module.Flat K (V ⧸ N n) := by
  have hs := flat_filtration_steps N hmono hzero hgrades
  refine ⟨flat_of_exhaustive_steps N hmono hexh hs, hs, fun n ↦ ?_⟩
  let T (m : ℕ) := (N (n + m)).map (N n).mkQ
  have hT : Monotone T := fun _ _ h ↦ Submodule.map_mono (hmono (Nat.add_le_add_left h n))
  apply flat_of_exhaustive_steps T hT
  · intro x
    obtain ⟨y, rfl⟩ := (N n).mkQ_surjective x
    obtain ⟨m, hm⟩ := hexh y
    exact ⟨m, y, hmono (Nat.le_add_left m n) hm, rfl⟩
  · apply flat_filtration_steps T hT
    · change Module.Flat K ((N n).map (N n).mkQ)
      rw [Submodule.mkQ_map_self]
      infer_instance
    · intro m
      exact flat_grade_map_mkQ (hmono (Nat.le_add_right n m)) (hgrades (n + m))

end TauCeti.Prismatic.Nygaard
