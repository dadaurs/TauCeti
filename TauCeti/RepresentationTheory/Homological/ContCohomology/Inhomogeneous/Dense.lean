/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ToOrdinary
public import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# Restriction to dense subgroups in degree zero

Degree-zero cochains extend uniquely when coefficients are identified.
Density detects the cocycle condition and detects primitives in degree one.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex

universe u

variable {k G D : Type u} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group D]
  (X : TopRep.{u} k G) (A : Rep k D) (φ : D →* G) (e : X.V ≃ₗ[k] A)
  (he : ∀ g m, e (X.ρ (φ g) m) = A.ρ g (e m))
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)

local notation "r" => toOrdinaryCochains X A φ e.toLinearMap he hX
local notation "K" => continuousInhomogeneousCochains X hX
local notation "L" => groupCohomology.inhomogeneousCochains A

theorem toOrdinaryCochains_zero_surjective : Function.Surjective ((r).f 0).hom := by
  intro y
  refine ⟨ContinuousMap.const _ (e.symm (y Fin.elim0)), funext fun q ↦ ?_⟩
  rw [toOrdinaryCochains_apply]
  change e (e.symm (y Fin.elim0)) = y q
  rw [e.apply_symm_apply, Subsingleton.elim q Fin.elim0]

variable [T2Space X.V] (hφ : DenseRange φ)

include hφ in
theorem toOrdinaryCochains_cycle_of_cycle {n m : ℕ} (x : (K).X n)
    (hx : (L).d n m ((r).f n x) = 0) : (K).d n m x = 0 := by
  apply toOrdinaryCochains_injective X A φ e.toLinearMap he hX hφ e.injective m
  exact (Hom.comm_apply r n m x).symm.trans (hx.trans (map_zero _).symm)

include hφ in
theorem toOrdinaryCochains_primitive {p n : ℕ} (x : (K).X n)
    (a : (K).X p) (ha : (L).d p n ((r).f p a) = (r).f n x) : (K).d p n a = x := by
  apply toOrdinaryCochains_injective X A φ e.toLinearMap he hX hφ e.injective n
  exact (Hom.comm_apply r p n a).symm.trans ha

include hφ in
theorem toOrdinaryCochains_quasiIsoAt_zero : QuasiIsoAt r 0 := by
  refine (moduleCat_quasiIsoAt_iff r (p := 0) (m := 1) (by simp) (by simp)).mpr ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := toOrdinaryCochains_zero_surjective X A φ e he hX y
    refine ⟨x, toOrdinaryCochains_cycle_of_cycle X A φ e he hX hφ x hy, 0, ?_⟩
    rw [map_zero, sub_self]
  · intro x _ b hb
    obtain ⟨a, rfl⟩ := toOrdinaryCochains_zero_surjective X A φ e he hX b
    exact ⟨a, toOrdinaryCochains_primitive X A φ e he hX hφ x a hb⟩

include hφ in
theorem toOrdinaryCochains_cycle_of_sub_boundary {p n m : ℕ} (x : (K).X n) (y : (L).X n)
    (hy : (L).d n m y = 0) (b : (L).X p) (hb : (L).d p n b = y - (r).f n x) :
    (K).d n m x = 0 := by
  apply toOrdinaryCochains_cycle_of_cycle X A φ e he hX hφ
  have eq := ConcreteCategory.congr_hom ((L).d_comp_d p n m) b
  rw [ConcreteCategory.comp_apply, hb, map_sub, hy, zero_sub] at eq
  exact neg_eq_zero.mp eq

end TopRep
