/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Dense
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Module
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CompactPrimitive
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice.Representative

/-!
# Quasi-isomorphism in low degrees for the p-adic lattice

Restriction of continuous cochains induces isomorphisms on homology through
degree two. The proofs use continuous extension of crossed homomorphisms,
primitives, and representatives on the integer lattice.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open CategoryTheory HomologicalComplex TopRep

universe u

variable {k ι : Type u} [CommRing k] [TopologicalSpace k] [Finite ι]
  {p : ℕ} [Fact p.Prime]
  {M : Type u} [AddCommGroup M] [Module k M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul k M] [TotallyDisconnectedSpace M] [T2Space M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  [SMulCommClass (Multiplicative (ι → ℤ_[p])) k M]
  {A : Rep k (Multiplicative (ι → ℤ))}
  (hC : HasCompactProPCover p (Multiplicative (ι → ℤ_[p])) M)
  (e : M ≃ₗ[k] A) (he : ∀ g m, e (padicLatticeCast p ι g • m) = A.ρ g (e m))

local notation "D" => Multiplicative (ι → ℤ)
local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "φ" => padicLatticeCast p ι
local notation "r" => ordinaryRestriction φ e he
local notation "X" => ofContinuousModule k Γ M
local notation "hX" => continuous_ofContinuousModule_ρ k Γ M
local notation "hd" => denseRange_padicLatticeCast p ι
local notation "E" => e.toAddEquiv

include hC in
theorem ordinaryRestriction_quasiIsoAt_one : QuasiIsoAt r 1 := by
  have : T2Space (X).V := inferInstanceAs (T2Space M)
  let := DistribMulAction.compHom M φ
  refine (moduleCat_quasiIsoAt_iff r (p := 0) (m := 2) (by simp) (by simp)).mpr ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, -⟩ := existsUnique_continuous_crossed_of_cover hC (readCochain1 E y)
      (fun g h ↦ by
        have hc := (readCochain2_d E he y g h).symm
        rw [hy, map_zero, Pi.zero_apply, sub_add_eq_add_sub, sub_eq_zero] at hc
        exact hc.symm)
    let x : C(Fin 1 → Γ, M) := ⟨fun q ↦ z.val (q 0),
      (mem_Z1_iff.mp z.property).1.comp (continuous_apply 0)⟩
    have hx : (r).f 1 x = y := by
      apply readCochain1_injective E
      funext g
      rw [readCochain1_restriction]
      exact hz g
    refine ⟨x, toOrdinaryCochains_cycle_of_cycle X A φ e he hX hd x ?_, 0, ?_⟩
    · exact (congrArg _ hx).trans hy
    · rw [hx, map_zero, sub_self]
  · intro x _ b hb
    obtain ⟨a, ha⟩ := toOrdinaryCochains_zero_surjective X A φ e he hX b
    refine ⟨a, toOrdinaryCochains_primitive X A φ e he hX hd x a ?_⟩
    exact (congrArg _ ha).trans hb

include hC in
theorem ordinaryRestriction_quasiIsoAt_two : QuasiIsoAt r 2 := by
  have : T2Space (X).V := inferInstanceAs (T2Space M)
  let := DistribMulAction.compHom M φ
  have : ContinuousSMul D M :=
    ⟨((show Continuous (φ : D → Γ) from continuous_of_discreteTopology).comp
      continuous_fst).smul continuous_snd⟩
  refine (moduleCat_quasiIsoAt_iff r (p := 1) (m := 3) (by simp) (by simp)).mpr ⟨?_, ?_⟩
  · intro y hy
    let z : Z2 D M := ⟨readCochain2 E y, mem_Z2_iff.mpr
      ⟨continuous_of_discreteTopology, readCochain2_isCocycle E he y hy⟩⟩
    obtain ⟨w, b, hw⟩ := exists_continuous_representative_of_cover hC (fun _ _ ↦ rfl) z
    let x : C(Fin 2 → Γ, M) := ⟨fun q ↦ w.val (q 0, q 1),
      (mem_Z2_iff.mp w.property).1.comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
    obtain ⟨a, ha⟩ := readCochain1_surjective E (-b)
    have hb : (groupCohomology.inhomogeneousCochains A).d 1 2 a = y - (r).f 2 x := by
      apply readCochain2_injective E
      funext ⟨g, h⟩
      rw [readCochain2_d E he, ha, map_sub, Pi.sub_apply, readCochain2_restriction]
      change g • -b h - -b (g * h) + -b g = z.val (g, h) - w.val (φ g, φ h)
      rw [hw, smul_neg]
      abel
    exact ⟨x, toOrdinaryCochains_cycle_of_sub_boundary X A φ e he hX hd x y hy a hb, a, hb⟩
  · intro x hx b hb
    let F : Γ × Γ → M := fun q ↦ x ![q.1, q.2]
    have hF : Continuous F :=
      (show Continuous (x : C(Fin 2 → Γ, M)) from x.continuous).comp (by fun_prop)
    have read (c : C(Fin 2 → Γ, M)) := readCochain2_restriction φ e he c
    have hr : (fun q : D × D ↦ F (φ q.1, φ q.2)) = readCochain2 E ((r).f 2 x) :=
      funext fun q ↦ (read x q.1 q.2).symm
    have hz : F ∈ Z2 Γ M := by
      apply mem_Z2_of_dense φ hd (fun _ _ ↦ rfl) hF
      rw [hr]
      exact mem_Z2_iff.mpr ⟨continuous_of_discreteTopology,
        readCochain2_isCocycle E he _ (by rw [Hom.comm_apply, hx, map_zero])⟩
    obtain ⟨c, ⟨hc, -, ec⟩, -⟩ := existsUnique_continuous_primitive_of_cover hC
      ⟨F, hz⟩ (readCochain1 E b) (fun g h ↦ by
        have q := (readCochain2_d E he b g h).symm
        rw [hb, ← hr] at q
        exact q)
    let a : C(Fin 1 → Γ, M) := ⟨fun q ↦ c (q 0), hc.comp (continuous_apply 0)⟩
    have ha : (r).f 1 a = b := by
      apply readCochain1_injective E
      funext g
      rw [readCochain1_restriction]
      exact ec g
    refine ⟨a, toOrdinaryCochains_primitive X A φ e he hX hd x a ?_⟩
    exact (congrArg _ ha).trans hb

include hC in
theorem ordinaryRestriction_quasiIsoAt_of_le_two (n : ℕ) (hn : n ≤ 2) :
    QuasiIsoAt r n := by
  have : T2Space (X).V := inferInstanceAs (T2Space M)
  interval_cases n
  · exact toOrdinaryCochains_quasiIsoAt_zero X A φ e he hX hd
  · exact ordinaryRestriction_quasiIsoAt_one hC e he
  · exact ordinaryRestriction_quasiIsoAt_two hC e he

end TauCeti.ContCohomology
