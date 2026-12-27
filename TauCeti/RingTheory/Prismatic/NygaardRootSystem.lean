/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.RootsOfUnity.CompatibleRoots

/-!
# Root systems for a cyclotomic Nygaard coordinate

For a `p`-adically complete domain one can construct the cyclotomic tilt parameter from
primitive roots at each finite level. This also applies to domains that are far from
absolutely integrally closed. A prescribed primitive root at any one level can be retained.
-/

public section

open Ideal

variable {A : Type*} [CommRing A] [IsDomain A] {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

/-- Any `p ^ n`-th root lifts along the power map provided the next level splits. -/
theorem exists_pow_eq_of_pow_prime_pow_eq_one {n : ℕ} [HasEnoughRootsOfUnity A (p ^ (n + 1))]
    {x : A} (hx : x ^ (p ^ n) = 1) : ∃ y : A, y ^ p = x := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A (p ^ (n + 1))
  obtain ⟨k, -, hk⟩ := (hz.pow (pow_pos hp.out.pos _) (pow_succ' p n)).eq_pow_of_pow_eq_one hx
  exact ⟨z ^ k, by rw [← pow_mul, mul_comm, pow_mul, hk]⟩

/-- The chosen roots are primitive in every domain with enough `p`-power roots. -/
theorem isPrimitiveRoot_compatibleCyclotomicRoot_of_enough
    (h : ∀ n : ℕ, HasEnoughRootsOfUnity A (p ^ n)) (n : ℕ) :
    IsPrimitiveRoot (compatibleCyclotomicRoot p A n) (p ^ (n + 1)) := by
  induction n with
  | zero =>
    have : HasEnoughRootsOfUnity A p := by simpa using h 1
    simpa using (isPrimitiveRoot_compatibleCyclotomicRoot_zero (p := p) (M := A))
  | succ n ih =>
    have := h (n + 1 + 1)
    apply IsPrimitiveRoot.of_pow (Nat.succ_ne_zero _)
    rw [compatibleCyclotomicRoot_succ,
      Classical.epsilon_spec (exists_pow_eq_of_pow_prime_pow_eq_one ih.pow_eq_one)]
    exact ih

/-- The chosen roots are compatible in every domain with enough `p`-power roots. -/
theorem compatibleCyclotomicRoot_succ_pow_of_enough
    (h : ∀ n : ℕ, HasEnoughRootsOfUnity A (p ^ n)) (n : ℕ) :
    compatibleCyclotomicRoot p A (n + 1) ^ p = compatibleCyclotomicRoot p A n := by
  have := h (n + 1 + 1)
  rw [compatibleCyclotomicRoot_succ]
  exact Classical.epsilon_spec (exists_pow_eq_of_pow_prime_pow_eq_one
    (isPrimitiveRoot_compatibleCyclotomicRoot_of_enough h n).pow_eq_one)

end TauCeti

namespace PreTilt

open TauCeti

variable [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A]

/-- Existence of the cyclotomic parameter is detected separately at each finite level. -/
theorem exists_isPrimitiveRootSystem_iff :
    (∃ ε : PreTilt A p, IsPrimitiveRootSystem ε) ↔
      ∀ n : ℕ, HasEnoughRootsOfUnity A (p ^ n) := by
  refine ⟨fun ⟨_, h⟩ ↦ h.hasEnoughRootsOfUnity, fun h ↦ ?_⟩
  let a := ofRoots _ (compatibleCyclotomicRoot_succ_pow_of_enough h)
  refine ⟨frobeniusEquiv (PreTilt A p) p a, isPrimitiveRootSystem_iff_isPrimitiveRoot.mpr ?_⟩
  rw [RingEquiv.symm_apply_apply]
  simpa [a] using isPrimitiveRoot_compatibleCyclotomicRoot_of_enough h 0

/-- One may prescribe a primitive root at an arbitrary positive level of the tower. -/
theorem exists_isPrimitiveRootSystem_untilt_eq
    (h : ∀ n : ℕ, HasEnoughRootsOfUnity A (p ^ n))
    {n : ℕ} {z : A} (hz : IsPrimitiveRoot z (p ^ (n + 1))) :
    ∃ ε : PreTilt A p, IsPrimitiveRootSystem ε ∧
      ((frobeniusEquiv (PreTilt A p) p).symm^[n + 1] ε).untilt = z := by
  obtain ⟨ε, hε⟩ := exists_isPrimitiveRootSystem_iff.mpr h
  obtain ⟨k, -, hk, hkz⟩ := (hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm
    (n + 1)).isPrimitiveRoot_iff.mp hz
  refine ⟨ε ^ k, isPrimitiveRootSystem_iff_isPrimitiveRoot.mpr ?_, ?_⟩
  · rw [map_pow, map_pow]
    exact hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm.pow_of_coprime k
      (hk.of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero n)))
  · rw [iterate_map_pow, map_pow, hkz]

end PreTilt
