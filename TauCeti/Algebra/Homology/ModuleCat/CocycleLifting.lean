/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# A cocycle lifting criterion for quasi-isomorphisms

For a morphism `f` of nonnegative cochain complexes, a cocycle `x` with
`f x = d y` admits a primitive `a` with `f a = y` up to a coboundary
precisely when the corresponding cohomology class lifts compatibly.
The criterion keeps the injectivity test in degree zero separate.
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

universe u v

variable {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ L)

local notation "prev" n:max => ComplexShape.prev (ComplexShape.up ℕ) n

/-- Simultaneous lifting of a cocycle and a primitive of its image, allowing
a coboundary in the target. -/
@[expose] def LiftsCocycles : Prop :=
  ∀ (n : ℕ) (x : K.X (n + 1)) (y : L.X n), K.d (n + 1) (n + 2) x = 0 →
    f.f (n + 1) x = L.d n (n + 1) y →
    ∃ (a : K.X n) (b : L.X (prev n)),
      K.d n (n + 1) a = x ∧ f.f n a - L.d (prev n) n b = y

/-- The degree zero condition, where there are no incoming boundaries. -/
@[expose] def InjectiveOnZeroCocycles : Prop :=
  ∀ x : K.X 0, K.d 0 1 x = 0 → f.f 0 x = 0 → x = 0

private theorem bijective_homologyMap_iff :
    QuasiIso f ↔ ∀ n, Function.Bijective (homologyMap f n).hom := by
  rw [quasiIso_iff]
  exact forall_congr' fun n ↦ (quasiIsoAt_iff_isIso_homologyMap f n).trans
    (ConcreteCategory.isIso_iff_bijective _)

theorem liftsCocycles_of_quasiIso (hf : QuasiIso f) : LiftsCocycles f := by
  have h := (bijective_homologyMap_iff f).mp hf
  intro n x y hx hy
  let z := K.moduleCatCyclesMk x (n + 2) (by simp) hx
  have hz : K.iCycles (n + 1) z = x := K.iCycles_moduleCatCyclesMk _ _ _ _ _
  have hzero : K.homologyπ (n + 1) z = 0 := by
    apply (h (n + 1)).injective
    rw [map_zero, moduleCat_homologyMap_homologyπ]
    apply (L.moduleCat_homologyπ_eq_zero_iff_exists_d_eq (m := n) (by simp) _).mpr
    exact ⟨y, by rw [moduleCat_iCycles_cyclesMap_apply, hz, hy]⟩
  obtain ⟨a, ha⟩ := (K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq
    (m := n) (by simp) _).mp hzero
  rw [hz] at ha
  have hd : L.d n (n + 1) (f.f n a - y) = 0 := by
    rw [map_sub, Hom.comm_apply, ha, hy, sub_self]
  let w := L.moduleCatCyclesMk (f.f n a - y) (n + 1) (by simp) hd
  obtain ⟨c, hc⟩ := (h n).surjective (L.homologyπ n w)
  obtain ⟨t, rfl⟩ := K.moduleCat_homologyπ_surjective n c
  rw [moduleCat_homologyMap_homologyπ] at hc
  obtain ⟨b, hb⟩ := (L.moduleCat_homologyπ_eq_iff rfl _ _).mp hc.symm
  have hw : L.iCycles n w = f.f n a - y := L.iCycles_moduleCatCyclesMk _ _ _ _ _
  rw [hw, moduleCat_iCycles_cyclesMap_apply] at hb
  refine ⟨a - K.iCycles n t, b, ?_, ?_⟩
  · rw [map_sub, moduleCat_d_iCycles_apply, sub_zero, ha]
  · rw [map_sub, hb]
    abel

theorem injectiveOnZeroCocycles_of_quasiIso (hf : QuasiIso f) :
    InjectiveOnZeroCocycles f := by
  intro x hx hy
  let z := K.moduleCatCyclesMk x 1 (by simp) hx
  have hz : K.iCycles 0 z = x := K.iCycles_moduleCatCyclesMk _ _ _ _ _
  have hzero : K.homologyπ 0 z = 0 := by
    apply ((bijective_homologyMap_iff f).mp hf 0).injective
    rw [map_zero, moduleCat_homologyMap_homologyπ]
    have he : cyclesMap f 0 z = 0 := by
      apply L.moduleCat_iCycles_injective 0
      rw [moduleCat_iCycles_cyclesMap_apply, hz, hy, map_zero]
    rw [he, map_zero]
  rw [← hz, K.moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) z hzero, map_zero]

/-- A cochain map is a quasi-isomorphism exactly when it is injective on
degree-zero cocycles and solves the simultaneous lifting problem in all degrees. -/
theorem quasiIso_iff_liftsCocycles :
    QuasiIso f ↔ InjectiveOnZeroCocycles f ∧ LiftsCocycles f := by
  refine ⟨fun hf ↦ ⟨injectiveOnZeroCocycles_of_quasiIso f hf,
    liftsCocycles_of_quasiIso f hf⟩, ?_⟩
  rintro ⟨h₀, h⟩
  rw [bijective_homologyMap_iff]
  intro n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n z
    rw [moduleCat_homologyMap_homologyπ] at hz
    cases n with
    | zero =>
      have he := L.moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) _ hz
      have hzero : z = 0 := by
        apply K.moduleCat_iCycles_injective 0
        rw [map_zero]
        apply h₀ _ (moduleCat_d_iCycles_apply _ _ _ _)
        rw [← moduleCat_iCycles_cyclesMap_apply, he, map_zero]
      rw [hzero, map_zero]
    | succ n =>
      obtain ⟨y, hy⟩ := (L.moduleCat_homologyπ_eq_zero_iff_exists_d_eq
        (m := n) (by simp) _).mp hz
      rw [moduleCat_iCycles_cyclesMap_apply] at hy
      obtain ⟨a, _, ha, _⟩ := h n _ y (moduleCat_d_iCycles_apply _ _ _ _) hy.symm
      exact (K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq (m := n) (by simp) _).mpr ⟨a, ha⟩
  · intro z
    obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective n z
    obtain ⟨a, b, ha, hb⟩ := h n 0 (L.iCycles n z) (map_zero _)
      (by rw [map_zero, moduleCat_d_iCycles_apply])
    let w := K.moduleCatCyclesMk a _ (by simp) ha
    refine ⟨K.homologyπ n w, ?_⟩
    rw [moduleCat_homologyMap_homologyπ]
    apply (L.moduleCat_homologyπ_eq_iff rfl _ _).mpr
    refine ⟨b, ?_⟩
    have hw : K.iCycles n w = a := K.iCycles_moduleCatCyclesMk _ _ _ _ _
    rw [moduleCat_iCycles_cyclesMap_apply, hw, ← hb, sub_sub_cancel]

end CochainComplex
