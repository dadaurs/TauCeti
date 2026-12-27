/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.CompletedWeights
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Décalage of continuous cochains on nonintegral weight spaces

On the cochain level, extend continuous inhomogeneous cochains by zero in negative
degrees and apply principal décalage. For a completed sum of nontrivial prime-power
weight spaces the result is acyclic at the difference from one of a primitive root
of prime order.
-/

public section

namespace TopRep

open CategoryTheory ComplexShape HomologicalComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep.{max v w} k G} {a : k}

/-- Regularity on coefficients suffices for the termwise principal décalage model. -/
theorem regular_continuousCochains_extend (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
    (ha : IsSMulRegular X.V a) (i : ℤ) :
    IsSMulRegular (((continuousInhomogeneousCochains X hX).extend embeddingUpNat).X i) a := by
  let K := continuousInhomogeneousCochains X hX
  intro x y hxy
  by_cases hi : i < 0
  · have hz := isZero_extend_X K embeddingUpNat i fun n ↦ ne_of_gt
      (hi.trans_le (Int.natCast_nonneg n))
    exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim x y
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  let e := K.extendXIso embeddingUpNat (i := n) rfl
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  have hh : a • e.hom x = a • e.hom y := by
    rw [← map_smul, ← map_smul, show a • x = a • y from hxy]
  exact ContinuousMap.ext fun q ↦ ha (DFunLike.congr_fun hh q)

/-- Principal décalage of continuous cochains vanishes exactly when the chosen
scalar kills continuous cohomology in all degrees. -/
theorem acyclic_decalage_continuousCochains_iff [LocallyCompactSpace G]
    (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (ha : IsSMulRegular X.V a) :
    (CochainComplex.principalDecalage
      ((continuousInhomogeneousCochains X hX).extend embeddingUpNat) a
      (regular_continuousCochains_extend hX ha)).Acyclic ↔
      ∀ n, ∀ x : continuousCohomology n X, a • x = 0 := by
  let K := continuousInhomogeneousCochains X hX
  let e (n : ℕ) := K.extendHomologyIso embeddingUpNat (j := n) rfl ≪≫
    continuousInhomogeneousCochainsHomologyIso X hX n
  constructor
  · intro h n x
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (e n).hom).mp inferInstance x
    have hy := (CochainComplex.exactAt_principalDecalage_iff
      (regular_continuousCochains_extend hX ha)).mp (h n) y
    rw [← map_smul, hy, map_zero]
  · intro h i
    apply (CochainComplex.exactAt_principalDecalage_iff _).mpr
    intro x
    by_cases hi : i < 0
    · have hz := (exactAt_iff_isZero_homology _ _).mp
        (extend_exactAt K embeddingUpNat i fun n ↦ ne_of_gt (hi.trans_le (Int.natCast_nonneg n)))
      exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    apply (ModuleCat.mono_iff_injective (e n).hom).mp inferInstance
    rw [map_smul, map_zero]
    exact h n _

namespace IsAdicSum

variable {J : Type*} {Y : J → TopRep.{max v w} k G} {p : k} {π : ∀ j, X ⟶ Y j}
  (h : IsAdicSum p π) (hr : ∀ j, IsSMulRegular (Y j).V p)

include h hr

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A divisor of a power of the parameter is regular on the whole sum. -/
theorem regular_of_dvd_pow {e : ℕ} (ha : a ∣ p ^ e) : IsSMulRegular X.V a := by
  intro x y hxy
  obtain ⟨b, hb⟩ := ha
  apply h.ext
  intro j
  apply (hr j).pow e
  dsimp only
  rw [← map_smul, ← map_smul, hb, mul_comm, mul_smul, mul_smul, show a • x = a • y from hxy]

variable [CompactSpace G] [∀ j, T2Space (Y j).V]
  (hY : ∀ j, Continuous fun q : G × (Y j).V ↦ (Y j).ρ q.1 q.2)

/-- Nonintegral prime-power weights disappear under principal décalage. The topology
of the sum here is the adic topology for the rational prime. -/
theorem acyclic_decalage_prime_power_weights [IsDomain k] {l : ℕ} (hl : l.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ l) (hp : (l : k) ∣ p)
    (hw : ∀ j, ∃ (g : G) (r : k) (n : ℕ), (∀ z, Commute g z) ∧
      (∀ x, (Y j).ρ g x = r • x) ∧ r ^ (l ^ n) = 1 ∧ r ≠ 1) :
    (CochainComplex.principalDecalage
      ((continuousInhomogeneousCochains X (h.continuous_action hY)).extend embeddingUpNat)
      (ζ - 1) (regular_continuousCochains_extend (h.continuous_action hY)
        (h.regular_of_dvd_pow hr (e := 1)
          (by rw [pow_one]; exact (hζ.sub_one_dvd_natCast hl.one_lt).trans hp)))).Acyclic :=
  (acyclic_decalage_continuousCochains_iff (h.continuous_action hY)
    (h.regular_of_dvd_pow hr (a := ζ - 1) (e := 1)
      (by rw [pow_one]; exact (hζ.sub_one_dvd_natCast hl.one_lt).trans hp))).mpr
    (h.annihilated_of_prime_power_weights hr hY hl hζ hp hw)

end IsAdicSum

end TopRep
