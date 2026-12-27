/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOnePrimePowerTest
public import Mathlib.RingTheory.FiniteType

/-!
# Prime-power obstructions to finite generation

If a prime p is a nonunit, no finite family generates the rank-one divided
power algebra or its augmentation ideal. In fact every sufficiently high
prime power gives an explicit missing generator. The result applies over
arbitrary coefficient rings, including non-Noetherian root quotients.
-/

public noncomputable section

namespace DividedPowerAlgebra

open Filter Ideal

variable {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (hu : ¬IsUnit (p : R))

local notation "D" => DividedPowerAlgebra R R
local notation "γ" k => dp R k (1 : R)

include hp hu

/-- No finitely generated subalgebra contains infinitely many of these prime powers. -/
theorem eventually_dp_notMem_adjoin (s : Finset D) :
    ∀ᶠ k : ℕ in atTop, dp R (p ^ k) (1 : R) ∉ Algebra.adjoin R (s : Set D) := by
  obtain ⟨z, hn, hz, hpz⟩ := exists_squareZero_of_not_isUnit hu
  have h : ∀ᶠ k in atTop, ∀ x ∈ s, primePowerLift hp k hz hpz R x =
      algebraMap R _ (augmentation R R x) :=
    (eventually_all_finset s).mpr fun x _ ↦ eventually_primePowerLift hp hz hpz x
  filter_upwards [h] with k hk
  let f := primePowerLift hp k hz hpz R
  let g := (Algebra.ofId R (TrivSqZeroExt (R ⧸ span {(p : R)})
    (R ⧸ span {(p : R)}))).comp (augmentation R R)
  have hl : Algebra.adjoin R (s : Set D) ≤ AlgHom.equalizer f g :=
    Algebra.adjoin_le fun x hx ↦ hk x hx
  intro hm
  have he : f (γ (p ^ k)) = g (γ (p ^ k)) := hl hm
  unfold f g at he
  rw [primePowerLift_dp_self, AlgHom.comp_apply,
    augmentation_dp_of_ne_zero (pow_ne_zero _ hp.ne_zero), map_zero] at he
  exact hn he

theorem not_finiteType_of_not_isUnit : ¬Algebra.FiniteType R D := by
  intro h
  obtain ⟨s, hs⟩ := h.out
  obtain ⟨k, hk⟩ := (eventually_dp_notMem_adjoin hp hu s).exists
  rw [hs] at hk
  exact hk (Algebra.mem_top)

/-- Likewise for ideal generators in the augmentation ideal. -/
theorem eventually_dp_notMem_span {s : Finset D}
    (hs : (s : Set D) ⊆ augmentationIdeal R R) :
    ∀ᶠ k : ℕ in atTop, dp R (p ^ k) (1 : R) ∉ span (s : Set D) := by
  obtain ⟨z, hn, hz, hpz⟩ := exists_squareZero_of_not_isUnit hu
  have h : ∀ᶠ k in atTop, ∀ x ∈ s, primePowerLift hp k hz hpz R x =
      algebraMap R _ (augmentation R R x) :=
    (eventually_all_finset s).mpr fun x _ ↦ eventually_primePowerLift hp hz hpz x
  filter_upwards [h] with k hk
  have hl : span (s : Set D) ≤ RingHom.ker (primePowerLift hp k hz hpz R).toRingHom := by
    refine Ideal.span_le.mpr fun x hx ↦ ?_
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hk x hx, mem_augmentationIdeal.mp (hs hx), map_zero]
  intro hm
  have he := RingHom.mem_ker.mp (hl hm)
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, primePowerLift_dp_self] at he
  exact hn he

theorem not_fg_augmentationIdeal : ¬(augmentationIdeal R R).FG := by
  rintro ⟨s, hs⟩
  have hl : (s : Set D) ⊆ augmentationIdeal R R := by
    rw [← hs]
    exact Ideal.subset_span
  obtain ⟨k, hk⟩ := (eventually_dp_notMem_span hp hu hl).exists
  apply hk
  exact hs.symm ▸ dp_mem_augmentationIdeal (pow_ne_zero k hp.ne_zero) (1 : R)

theorem not_isNoetherianRing_of_not_isUnit : ¬IsNoetherianRing D :=
  fun _ ↦ not_fg_augmentationIdeal hp hu (IsNoetherian.noetherian _)

end DividedPowerAlgebra
