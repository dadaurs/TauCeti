/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice.PowerExchange

/-!
# Extending the defect of an ordered product

The defect of an ordered lift and its exchanges with a variable power
can be interpolated simultaneously. Prepending one further power preserves
both properties.
-/

public noncomputable section

namespace TauCeti.ContCohomology.FibreCoordinates

variable {p : ℕ} [Fact p.Prime] {G M D E : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M] [DistribMulAction G M] [ContinuousSMul G M]
  [CommGroup D] [DistribMulAction D M] [Group E] {π : E →* D} (T : FibreCoordinates π M)
  (hG : IsProP p G) (hM : IsProP p (Multiplicative M)) (f : D →* G)
  (ha : ∀ (g : D) (m : M), f g • m = g • m)

/-- Data needed to continue interpolation after forming a partial ordered product. -/
structure Interpolates (p : ℕ) [Fact p.Prime] (s : D → E) : Prop where
  /-- Multiplicativity after projection. -/
  proj : ∀ x y, π (s (x * y)) = π (s x) * π (s y)
  /-- The defect extends continuously in both variables. -/
  defect : ∃ F : G × G → M, Continuous F ∧ ∀ x y, F (f x, f y) = T.defect s x y
  /-- Exchanges with powers of any fixed element extend continuously. -/
  exchange : ∀ b : E, ∃ F : G × ℤ_[p] → M, Continuous F ∧
    ∀ (x : D) (n : ℤ), F (f x, n) = T.exchange (s x) (b ^ n)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [IsTopologicalAddGroup M] [CompactSpace M] [TotallyDisconnectedSpace M]
  [DistribMulAction G M] [ContinuousSMul G M] in
theorem interpolates_one : T.Interpolates f p (fun _ ↦ 1) where
  proj _ _ := by simp
  defect := ⟨fun _ ↦ 0, continuous_const, fun _ _ ↦ by simp [defect_apply]⟩
  exchange b := ⟨fun _ ↦ 0, continuous_const, fun _ _ ↦ by simp⟩

include hG hM ha in
theorem interpolates_prepend {s : D → E} (hs : T.Interpolates f p s)
    (a : E) (A : D →* E) (n : D → ℤ) (hn : ∀ x, A x = a ^ n x)
    (l : G → ℤ_[p]) (hl : Continuous l) (hl' : ∀ x, l (f x) = n x) :
    T.Interpolates f p (fun x ↦ A x * s x) := by
  let u := fun x ↦ hG.padicPow (f (π a)) (l x)
  have hu : Continuous u := hG.continuous_padicPow.comp
    (show Continuous (fun x ↦ (l x, f (π a))) from hl.prodMk continuous_const)
  have hu' (x) : u (f x) = f (π (A x)) := by
    simp only [u, hl', hn, IsProP.padicPow_intCast, map_zpow]
  refine ⟨fun x y ↦ ?_, ?_, fun b ↦ ?_⟩
  · simp only [map_mul, hs.proj]
    exact mul_mul_mul_comm _ _ _ _
  · obtain ⟨F, hF, eF⟩ := hs.defect
    obtain ⟨B, hB, eB⟩ := hs.exchange a
    refine ⟨fun q ↦ u q.1 • B (q.1, l q.2) + u (q.1 * q.2) • F q, ?_, fun x y ↦ ?_⟩
    · fun_prop
    · simp only [hu', hl', ← map_mul f, eB, eF, ha, T.defect_prepend A s hs.proj]
      rw [hn y]
  · obtain ⟨B, hB, eB⟩ := hs.exchange b
    obtain ⟨P, hP, eP⟩ := T.exists_continuous_exchange hG hM f ha a b
    refine ⟨fun q ↦ P (l q.1, q.2) + u q.1 • B q, ?_, fun x m ↦ ?_⟩
    · fun_prop
    · simp only [hu', hl', eP, eB, ha, T.exchange_mul_left, hn]

end TauCeti.ContCohomology.FibreCoordinates
