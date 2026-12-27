/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.CompletedSumAction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.CompletedSumCohomology
public import TauCeti.RingTheory.RootsOfUnity.PowerAnnihilator
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Annihilators of continuous cohomology of completed weight spaces

In each summand a central element may act by a different scalar. A common multiple
of the differences from one kills continuous cohomology even on the completed sum,
provided it divides a power of the parameter of completion. In the nonintegral toric
case one can use the difference from one of a primitive root of prime order.
-/

public section

open CategoryTheory

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep.{max v w} k G}

namespace TauCeti.ContinuousCohomology

/-- A scalar central action yields an annihilator in all degrees, without inverting it. -/
theorem annihilated_of_central_scalar [LocallyCompactSpace G] {z : G}
    (hz : ∀ g, Commute z g) {r a : k} (hr : ∀ x, X.ρ z x = r • x)
    (ha : r - 1 ∣ a) (n : ℕ) (x : continuousCohomology n X) : a • x = 0 := by
  have hf (v : X.V) : (r • 𝟙 X).hom v = X.ρ z v := by
    simp [TopRep.hom_smul, ContIntertwiningMap.id_apply, hr]
  have h := map_eq_id_of_inner z (ContinuousMonoidHom.id G)
    (fun g ↦ by simp [mul_assoc, ← (hz g).eq]) (r • 𝟙 X)
    hf n
  rw [← continuousCohomologyFunctor_map, coeffMap_smul_id] at h
  have hx : r • x = x := by
    have e := congrArg (fun f : continuousCohomology n X ⟶ continuousCohomology n X ↦ f.hom x) h
    simpa using e
  obtain ⟨b, rfl⟩ := ha
  rw [mul_comm, mul_smul, sub_smul, hx, one_smul, sub_self, smul_zero]

end TauCeti.ContinuousCohomology

namespace TopRep.IsAdicSum

variable [CompactSpace G] {J : Type*} {Y : J → TopRep.{max v w} k G}
  [∀ j, T2Space (Y j).V] {p : k} {π : ∀ j, X ⟶ Y j}
  (h : IsAdicSum p π) (hr : ∀ j, IsSMulRegular (Y j).V p)
  (hY : ∀ j, Continuous fun q : G × (Y j).V ↦ (Y j).ρ q.1 q.2)

include h hr hY

/-- Each coordinate can use its own central element. Only the annihilator and its
divisibility bound must be uniform. -/
theorem annihilated_of_weights {a : k} {e : ℕ} (ha : a ∣ p ^ e)
    (hw : ∀ j, ∃ (g : G) (r : k), (∀ z, Commute g z) ∧
      (∀ x, (Y j).ρ g x = r • x) ∧ r - 1 ∣ a)
    (i : ℕ) (x : continuousCohomology i X) : a • x = 0 := by
  have ht (j : J) (y : continuousCohomology i (Y j)) : a • y = 0 := by
    obtain ⟨g, r, hg, hy, hd⟩ := hw j
    exact TauCeti.ContinuousCohomology.annihilated_of_central_scalar hg hy hd i y
  have hp (j : J) (y : continuousCohomology i (Y j)) : p ^ e • y = 0 := by
    obtain ⟨b, hb⟩ := ha
    rw [hb, mul_comm, mul_smul, ht, smul_zero]
  apply h.injective_of_annihilated hr (h.continuous_action hY) hY i e hp
  funext j
  dsimp only
  rw [map_smul, map_zero, ht]

/-- For a completed sum of nonintegral weight spaces, a single root of prime order
gives the annihilator in every degree. Neither a common direction nor a bound on the
orders of the eigenvalues is required. -/
theorem annihilated_of_prime_power_weights [IsDomain k] {l : ℕ} (hl : l.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ l) (hp : (l : k) ∣ p)
    (hw : ∀ j, ∃ (g : G) (r : k) (n : ℕ), (∀ z, Commute g z) ∧
      (∀ x, (Y j).ρ g x = r • x) ∧ r ^ (l ^ n) = 1 ∧ r ≠ 1)
    (i : ℕ) (x : continuousCohomology i X) : (ζ - 1) • x = 0 := by
  refine h.annihilated_of_weights hr hY (e := 1)
    (by rw [pow_one]; exact (hζ.sub_one_dvd_natCast hl.one_lt).trans hp) ?_ i x
  intro j
  obtain ⟨g, r, n, hg, hy, hpow, hne⟩ := hw j
  exact ⟨g, r, hg, hy, hζ.sub_one_dvd_sub_one_of_prime_pow hl hpow hne⟩

end TopRep.IsAdicSum
