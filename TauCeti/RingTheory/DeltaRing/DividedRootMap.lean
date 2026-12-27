/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.DividedRootFactorial
import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.DeltaRing.Torsion

/-!
# Detecting delta compatibility on divided root towers

A Frobenius-compatible map of rings respects δ on the image of Frobenius,
since the possible error is killed by p and hence by Frobenius. If the
parameters of two towers come from this image, their recursive coefficients
correspond. Thus a map preserving the normalized powers respects δ on
every divided coordinate, even when the target has p-torsion.
-/

public section

namespace TauCeti.DeltaRing

open QCrys

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {f : A →+* B}
  (hφ : Function.Semiconj f (frobenius p A) (frobenius p B))

include hφ in
/-- A ring map intertwining Frobenius becomes a δ-map after composing with Frobenius. -/
theorem isDeltaMap_comp_frobenius_of_semiconj : IsDeltaMap p (f.comp (frobenius p A)) := by
  refine ⟨fun x ↦ ?_⟩
  have h : (p : B) * (f (delta p x) - delta p (f x)) = 0 := by
    rw [mul_sub, ← map_natCast f, ← map_mul, ← frobenius_sub_pow, map_sub, hφ, map_pow,
      map_natCast, frobenius_sub_pow, sub_self]
  have he := frobenius_eq_zero_of_natCast_mul_eq_zero h
  rw [map_sub, sub_eq_zero] at he
  rw [RingHom.comp_apply, RingHom.comp_apply, hφ, hφ, delta_frobenius, he]

include hφ in
/-- The δ-identity holds pointwise on the image of the source Frobenius. -/
theorem map_delta_of_mem_range_frobenius {x : A} (hx : x ∈ Set.range (frobenius p A)) :
    f (delta p x) = delta p (f x) := by
  obtain ⟨a, rfl⟩ := hx
  rw [← isDeltaMap_frobenius.map_delta]
  exact (isDeltaMap_comp_frobenius_of_semiconj hφ).map_delta a

namespace RootDatum

variable (t : RootDatum p A) (u : RootDatum p B)
  (hd : f t.d = u.d) (hc : f t.c = u.c)
  (he : t.d ∈ Set.range (frobenius p A)) (ha : t.c ∈ Set.range (frobenius p A))

include hφ hd hc he ha in
/-- The coefficient sequence is preserved when the two initial parameters
have Frobenius preimages, even before knowing that the map respects δ. -/
theorem map_coeff_of_semiconj (n : ℕ) : f (t.coeff n) = u.coeff n := by
  suffices H : ∃ a, frobenius p A a = t.coeff n ∧ f (frobenius p A a) = u.coeff n by
    obtain ⟨a, h, h'⟩ := H
    rwa [← h]
  induction n with
  | zero =>
    obtain ⟨a, h⟩ := ha
    exact ⟨a, by rw [h, coeff_zero], by rw [h, hc, coeff_zero]⟩
  | succ n ih =>
    obtain ⟨a, h, h'⟩ := ih
    obtain ⟨e, h₀⟩ := he
    let b := (frobenius p A)^[n] e
    have hb : frobenius p A b = (frobenius p A)^[n] t.d := by
      rw [← h₀, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hb' : f (frobenius p A b) = (frobenius p B)^[n] u.d := by
      rw [hb, hφ.iterate_right n, hd]
    refine ⟨rootStepCoeff p b a, ?_, ?_⟩
    · rw [isDeltaMap_frobenius.map_rootStepCoeff, hb, h, t.coeff_succ]
    · rw [← RingHom.comp_apply, (isDeltaMap_comp_frobenius_of_semiconj hφ).map_rootStepCoeff,
        RingHom.comp_apply, RingHom.comp_apply, hb', h', u.coeff_succ]

variable {q : A} (hq : t.d = qInteger q p)
  (hz : ∀ n, f (t.qDividedPower q n) = u.qDividedPower (f q) n)

include hd hq hz in
/-- The normalized powers recover the entire coordinate tower. -/
theorem map_coord_of_qDividedPower (n : ℕ) : f (t.coord n) = u.coord n := by
  have hu : u.d = qInteger (f q) p := by rw [← hd, hq, map_qInteger]
  have hn : p ^ n < p ^ (n + 1) := pow_lt_pow_right₀ hp.out.one_lt n.lt_succ_self
  rw [← t.digitProduct_pow_self, ← u.digitProduct_pow_self,
    ← t.weight_mul_qDividedPower_of_lt hq hn, ← u.weight_mul_qDividedPower_of_lt hu hn,
    map_mul, map_qDigitWeight, hz]

include hφ hd hc he ha hq hz in
/-- On all the divided coordinates the possible p-torsion error vanishes. -/
theorem map_delta_coord_of_qDividedPower (n : ℕ) :
    f (delta p (t.coord n)) = delta p (f (t.coord n)) := by
  rw [t.delta_coord, map_mul, t.map_coeff_of_semiconj hφ u hd hc he ha,
    t.map_coord_of_qDividedPower u hd hq hz, t.map_coord_of_qDividedPower u hd hq hz,
    u.delta_coord]

end RootDatum

end TauCeti.DeltaRing
