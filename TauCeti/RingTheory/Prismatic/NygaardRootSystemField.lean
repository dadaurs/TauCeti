/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRootSystem
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.RingTheory.Perfectoid.Pair
public import TauCeti.RingTheory.Huber.Normed

/-!
# Cyclotomic parameters over perfectoid fields

The ring of integers of a perfectoid field has a primitive tilt parameter exactly when the
field contains all `p`-power roots of unity. This criterion makes no algebraic closure assumption.
-/

public section

namespace TauCeti.Perfectoid

open Huber

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- A field and its valuation ring contain the same primitive roots of fixed positive order. -/
theorem hasEnoughRootsOfUnity_powerBoundedSubring_iff (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity (powerBoundedSubring K) n ↔ HasEnoughRootsOfUnity K n := by
  let i := (powerBoundedSubring K).subtype
  have hi : Function.Injective i := Subtype.val_injective
  constructor
  · intro h
    obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (powerBoundedSubring K) n
    exact ⟨⟨_, hx.map_of_injective hi⟩, rootsOfUnity.isCyclic _ _⟩
  intro h
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hx1 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) (NeZero.ne n)).mp
    (by rw [← norm_pow, hx.pow_eq_one, norm_one])
  let z : powerBoundedSubring K :=
    ⟨x, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hx1.le)⟩
  have hz : IsPrimitiveRoot (i z) n := hx
  exact ⟨⟨z, hz.of_map_of_injective hi⟩, rootsOfUnity.isCyclic _ _⟩

variable [CompleteSpace K] [IsPerfectoidField p K] [Fact ¬IsUnit (p : powerBoundedSubring K)]

/-- Existence of a primitive tilt parameter for the ring of integers can be tested in `K`. -/
theorem exists_isPrimitiveRootSystem_powerBoundedSubring_iff :
    (∃ ε : PreTilt (powerBoundedSubring K) p, PreTilt.IsPrimitiveRootSystem ε) ↔
      ∀ n : ℕ, HasEnoughRootsOfUnity K (p ^ n) := by
  rw [PreTilt.exists_isPrimitiveRootSystem_iff]
  exact forall_congr' fun _ ↦ hasEnoughRootsOfUnity_powerBoundedSubring_iff _

end TauCeti.Perfectoid
