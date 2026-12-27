/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.DividedRootGamma
public import TauCeti.RingTheory.Prismatic.DividedRootProduct
public import TauCeti.RingTheory.Prismatic.QPDPair

/-!
# Normalized powers in a q-PD pair

A rank-one element of the q-PD ideal has compatible normalized powers of
every order. Positive powers remain in that ideal, and maps of q-PD pairs
commute with them. The only required nonzerodivisor is the initial q-integer.
-/

public noncomputable section

namespace TauCeti.QCrys.QPDPair

open DeltaRing Prismatic.Nygaard

variable {p : ℕ} [hp : Fact p.Prime] {D E : Type*} [CommRing D] [CommRing E]
  [DeltaRing p D] [DeltaRing p E] (P : QPDPair p D) {x : D}
  (hx : x ∈ P.ideal) (hδ : delta p x = 0)

section ChangeIdeal

open Ideal

variable (I : Ideal D) (hI : P.q - 1 ∈ I)
  (hc : IsDerivedComplete (span {(p : D)} ⊔ span {qInteger P.q p}) I)
  (hγ : I ≤ gammaIdeal P.isRegular_qInteger I)

/-- A derived complete γ-stable ideal in the first Nygaard step, containing
q - 1, defines a q-PD pair with the same ambient ring and parameter. -/
def withIdeal (I : Ideal D) (hI : P.q - 1 ∈ I)
    (hc : IsDerivedComplete (span {(p : D)} ⊔ span {qInteger P.q p}) I)
    (hγ : I ≤ gammaIdeal P.isRegular_qInteger I) : QPDPair p D where
  q := P.q
  ideal := I
  delta_q_eq_zero := P.delta_q_eq_zero
  sub_one_mem := hI
  isDerivedComplete := P.isDerivedComplete
  isDerivedComplete_ideal := hc
  le_frobeniusPreimageIdeal := hγ.trans (gammaIdeal_le_frobeniusPreimageIdeal _ _)
  gamma_mem hx := gamma_mem_of_mem_gammaIdeal _ (hγ hx)
  isRegular_qInteger := P.isRegular_qInteger
  bounded_torsion := P.bounded_torsion
  isLeftRegular_natCast := P.isLeftRegular_natCast
  exists_hasCompleteTorAmplitude := P.exists_hasCompleteTorAmplitude

@[simp]
theorem withIdeal_q : (P.withIdeal I hI hc hγ).q = P.q := by rfl

@[simp]
theorem withIdeal_ideal : (P.withIdeal I hI hc hγ).ideal = I := by rfl

@[simp]
theorem withIdeal_prism : (P.withIdeal I hI hc hγ).prism = P.prism := by
  apply Prism.ext
  rw [prism_ideal, withIdeal_q, prism_ideal]

end ChangeIdeal

include hx in
/-- The q-PD ideal lies in the first Nygaard ideal of the underlying prism. -/
theorem mem_fil_one : x ∈ fil (DeltaRing.frobenius p D) P.prism.ideal 1 := by
  rw [prism_ideal, fil_one_qInteger]
  exact P.le_frobeniusPreimageIdeal hx

/-- The divided root datum of a rank-one element of the q-PD ideal. -/
def rootDatum (hx : x ∈ P.ideal) (hδ : delta p x = 0) : RootDatum p D :=
  Prism.qRootDatum P.prism_ideal (P.mem_fil_one hx) hδ

/-- All powers of p in the divided tower remain in the ideal. -/
theorem rootDatum_coord_mem (i : ℕ) : (P.rootDatum hx hδ).coord i ∈ P.ideal := by
  unfold rootDatum
  refine RootDatum.coord_mem _ (Prism.qRootDatum_d _ _ _) (Prism.qRootDatum_c _ _ _)
    P.isRegular_qInteger ?_ (fun _ ↦ P.gamma_mem) i
  rwa [Prism.qRootDatum_x]

/-- The normalized n-th power of a rank-one element of a q-PD ideal. -/
def rootPower (hx : x ∈ P.ideal) (hδ : delta p x = 0) (n : ℕ) : D :=
  (P.rootDatum hx hδ).qDividedPower P.q n

/-- Multiplying by the q-factorial gives the ordinary power. -/
theorem qFactorial_mul_rootPower (n : ℕ) :
    qFactorial P.q n * P.rootPower hx hδ n = x ^ n :=
  Prism.qFactorial_mul_qRootDatum_qDividedPower P.prism_ideal (P.mem_fil_one hx) hδ
    P.delta_q_eq_zero n

/-- Positive normalized powers lie in the q-PD ideal. -/
theorem rootPower_mem {n : ℕ} (hn : 0 < n) : P.rootPower hx hδ n ∈ P.ideal := by
  unfold rootPower rootDatum
  refine RootDatum.qDividedPower_mem _ (Prism.qRootDatum_d _ _ _) (Prism.qRootDatum_c _ _ _)
    P.isRegular_qInteger ?_ (fun _ ↦ P.gamma_mem) hn
  rwa [Prism.qRootDatum_x]

/-- The n-th normalized power has Nygaard degree at least n. -/
theorem rootPower_mem_fil (n : ℕ) :
    P.rootPower hx hδ n ∈ fil (DeltaRing.frobenius p D) P.prism.ideal n := by
  unfold rootPower rootDatum
  have h := RootDatum.qDividedPower_mem_fil _ (Prism.qRootDatum_d P.prism_ideal
    (P.mem_fil_one hx) hδ) (frobenius_apply_of_delta_eq_zero P.delta_q_eq_zero)
    (Prism.qRootDatum_c _ _ _) n
  rwa [Prism.qRootDatum_d, ← P.prism_ideal] at h

/-- The normalized powers have the integral carry multiplication law. -/
theorem rootPower_mul_rootPower (m n : ℕ) :
    P.rootPower hx hδ m * P.rootPower hx hδ n =
      qCarryCoeff P.q p m n * P.rootPower hx hδ (m + n) :=
  (P.rootDatum hx hδ).qDividedPower_mul_qDividedPower
    (Prism.qRootDatum_d P.prism_ideal (P.mem_fil_one hx) hδ) P.delta_q_eq_zero m n

variable {P} {Q : QPDPair p E} (g : Hom P Q)

/-- Maps of q-PD pairs preserve γ on every element of the q-PD ideal. -/
theorem Hom.map_gamma (hx : x ∈ P.ideal) : g (gamma p P.q x) = gamma p Q.q (g x) := by
  have hr : IsRegular (qInteger (g.toRingHom P.q) p) := by
    rw [g.map_q]
    exact Q.isRegular_qInteger
  have h := g.isDeltaMap.map_gamma hr (P.le_frobeniusPreimageIdeal hx)
  rwa [g.map_q] at h

/-- Naturality of every normalized power, including after base change
to a q-PD pair with torsion. -/
theorem Hom.map_rootPower (n : ℕ) :
    g (P.rootPower hx hδ n) =
      Q.rootPower (g.map_mem hx) (by rw [← g.map_delta, hδ, map_zero]) n := by
  unfold rootPower rootDatum
  have he : g.toRingHom P.q = Q.q := g.map_q
  have h := RootDatum.map_qDividedPower _ (Prism.qRootDatum_d P.prism_ideal
    (P.mem_fil_one hx) hδ) (Q.rootDatum (g.map_mem hx) (by rw [← g.map_delta, hδ, map_zero]))
    g.isDeltaMap
  unfold rootDatum at h
  rw [he] at h
  refine h ?_ ?_ ?_ ?_ n
  · rw [Prism.qRootDatum_d, Prism.qRootDatum_d, QCrys.map_qInteger, he]
  · rw [Prism.qRootDatum_c, Prism.qRootDatum_c, map_zero]
  · rw [Prism.qRootDatum_x, Prism.qRootDatum_x]
    rfl
  · rw [Prism.qRootDatum_y, Prism.qRootDatum_y]
    exact g.map_gamma hx

end TauCeti.QCrys.QPDPair
