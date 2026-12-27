/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.PadicInt
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.AdicCompletion.RingHom
public import TauCeti.RingTheory.Ideal.Maps

/-!
# Delta maps from the p-adic integers

A map into a separated delta ring commutes with delta if it does so
on an adically dense subset. In particular, the map from the p-adic
integers into a p-adically separated delta ring is unique if it exists
and automatically commutes with delta, even in the presence of p-torsion.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]

section

variable [DeltaRing p A] [DeltaRing p B] {I : Ideal A} {J : Ideal B}
  [IsHausdorff J B] (hp : (p : A) ∈ I) (f : A →+* B) (hf : I ≤ J.comap f)

include hp hf in
/-- Commutation with delta can be checked on arbitrary approximations. -/
theorem isDeltaMap_of_approximation
    (hd : ∀ (n : ℕ) (x : A), ∃ y : A, x - y ∈ I ^ n ∧ f (delta p y) = delta p (f y)) :
    IsDeltaMap p f := by
  have hj : (p : B) ∈ J := by
    simpa using (show f p ∈ J from hf hp)
  refine ⟨fun x ↦ ?_⟩
  refine (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n ↦ SModEq.sub_mem.mpr ?_
  obtain ⟨y, hy, he⟩ := hd (n + 1) x
  have h₁ := Ideal.map_mem_pow_of_le_comap f hf (delta_sub_delta_mem_pow hp hy)
  have h₂ := Ideal.map_mem_pow_of_le_comap f hf hy
  rw [map_sub, he] at h₁
  rw [map_sub] at h₂
  rw [smul_eq_mul, Ideal.mul_top]
  simpa only [sub_sub_sub_cancel_right] using sub_mem h₁ (delta_sub_delta_mem_pow hj h₂)

end

variable [Fact p.Prime] [IsHausdorff (Ideal.span {(p : B)}) B]

/-- There is at most one ring map from the p-adic integers to a separated ring. -/
theorem padicInt_ringHom_ext (f g : ℤ_[p] →+* B) : f = g := by
  refine IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow
    (I := Ideal.span {(p : ℤ_[p])}) (J := Ideal.span {(p : B)})
    (ι := Nat.castRingHom ℤ_[p]) ?_ Ideal.span_natCast_le_comap
    Ideal.span_natCast_le_comap (Subsingleton.elim _ _)
  intro n x
  rw [Ideal.span_singleton_pow]
  exact ⟨x.appr n, PadicInt.appr_spec n x⟩

variable [DeltaRing p B]

/-- Every ring map out of the p-adic integers into a separated delta ring
commutes with the delta operator. -/
theorem isDeltaMap_padicInt (f : ℤ_[p] →+* B) : IsDeltaMap p f := by
  refine isDeltaMap_of_approximation (J := Ideal.span {(p : B)})
    (Ideal.mem_span_singleton_self (p : ℤ_[p])) f Ideal.span_natCast_le_comap ?_
  intro n x
  rw [Ideal.span_singleton_pow]
  refine ⟨x.appr n, PadicInt.appr_spec n x, ?_⟩
  rw [delta_natCast, map_intCast, map_natCast, delta_natCast]

/-- Frobenius fixes the image of the p-adic integers. -/
theorem frobenius_padicInt_map (f : ℤ_[p] →+* B) (x : ℤ_[p]) :
    frobenius p B (f x) = f x :=
  DFunLike.congr_fun (padicInt_ringHom_ext ((frobenius p B).comp f) f) x

end TauCeti.DeltaRing
