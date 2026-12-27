/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Level
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.PadicConstants
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Witt specialization of the cyclotomic localization

When a map from a perfect ring to a perfect field sends `ε` away from one, the
twisted cyclotomic period becomes a unit in the integral Witt ring of the field.
Thus the Witt map extends over the localization used in BKF linearizations.
-/

public section

noncomputable section

open WittVector

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S k : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [PerfectRing k p] (f : S →+* k) {ε : S}

/-- The image of the twisted cyclotomic period is a unit already before inverting `p`. -/
theorem isUnit_map_xiTilde (hε : f ε ≠ 1) :
    IsUnit (WittVector.map f (xiTilde p ε)) := by
  rw [← xiTildeLevel_one, map_xiTildeLevel, xiTildeLevel_one, xiTilde_eq]
  apply IsUnit.map
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (coeff_zero_xi_ne_zero p hε)

/-- Specialization to the integral Witt vectors of the field. -/
def xiTildeWittMap (hε : f ε ≠ 1) :
    Localization.Away (xiTilde p ε) →+* WittVector p k :=
  IsLocalization.Away.lift _ (isUnit_map_xiTilde p f hε)

@[simp]
theorem xiTildeWittMap_comp (hε : f ε ≠ 1) :
    (xiTildeWittMap p f hε).comp
      (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε))) = WittVector.map f :=
  IsLocalization.Away.lift_comp _ _

/-- For an embedding into a field this realizes the localization as a subring of
the integral Witt vectors. -/
theorem xiTildeWittMap_injective (hε : f ε ≠ 1) (hf : Function.Injective f) :
    Function.Injective (xiTildeWittMap p f hε) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (xiTilde p ε))]
  refine fun x y ↦ ⟨fun h ↦ congrArg _ h, fun h ↦ ?_⟩
  have hi : Function.Injective ((xiTildeWittMap p f hε).comp
      (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))) := by
    rw [xiTildeWittMap_comp]
    exact WittVector.map_injective f hf
  exact congrArg _ (hi h)

/-- The specialization intertwines the source and target Witt Frobenii. -/
theorem xiTildeWittMap_frobenius (hε : f ε ≠ 1) :
    let c := (xiTildeWittMap p f hε).comp
      (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    c.comp WittVector.frobenius = (WittVector.frobeniusEquiv p k).toRingHom.comp c := by
  dsimp only
  rw [xiTildeWittMap_comp]
  exact RingHom.ext fun x ↦ WittVector.map_frobenius f x

omit [CharP S p] [PerfectRing S p] [PerfectRing k p] in
/-- The cyclotomic parameter is a unit in the same integral Witt ring. -/
theorem isUnit_map_mu (hε : f ε ≠ 1) : IsUnit (WittVector.map f (mu p ε)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [WittVector.map_coeff, coeff_zero_mu, map_sub, map_one]
  exact sub_ne_zero.mpr hε

/-- Frobenius acts on a specialized cyclotomic power by the corresponding power of
the twisted period. Negative powers are taken in the units of the integral Witt ring. -/
theorem frobenius_map_mu_zpow (hε : f ε ≠ 1) (n : ℤ) :
    WittVector.frobenius (↑((isUnit_map_mu p f hε).unit ^ n) : WittVector p k) =
      (↑((isUnit_map_xiTilde p f hε).unit ^ n) : WittVector p k) *
      ↑((isUnit_map_mu p f hε).unit ^ n) := by
  let u := (isUnit_map_mu p f hε).unit
  let v := (isUnit_map_xiTilde p f hε).unit
  let F := Units.map (WittVector.frobenius : WittVector p k →+* WittVector p k).toMonoidHom
  have h : F u = v * u := by
    apply Units.ext
    change WittVector.frobenius (WittVector.map f (mu p ε)) =
      WittVector.map f (xiTilde p ε) * WittVector.map f (mu p ε)
    rw [← WittVector.map_frobenius, ← map_mul, ← frobeniusEquiv_mu_eq_xiTilde_mul]
    rfl
  exact congrArg Units.val (show F (u ^ n) = v ^ n * u ^ n by rw [map_zpow, h, mul_zpow])

/-- The integral eigenvectors for the `n`-th power of the twisted period are the
unique `p`-adic multiples of the `n`-th cyclotomic power. -/
theorem frobenius_eq_map_xiTilde_zpow_mul_iff (hε : f ε ≠ 1) (n : ℤ) (x : WittVector p k) :
    WittVector.frobenius x = (↑((isUnit_map_xiTilde p f hε).unit ^ n) : WittVector p k) * x ↔
      ∃! z : ℤ_[p], (↑((isUnit_map_mu p f hε).unit ^ n) : WittVector p k) *
        TauCeti.WittVector.padicConstants p k z = x := by
  let u := (isUnit_map_mu p f hε).unit ^ n
  let v := (isUnit_map_xiTilde p f hε).unit ^ n
  obtain ⟨y, rfl⟩ : ∃ y : WittVector p k, ↑u * y = x :=
    (IsUnit.isUnit_iff_mulLeft_bijective.mp u.isUnit).2 x
  have hu : WittVector.frobenius (u : WittVector p k) = ↑v * ↑u :=
    frobenius_map_mu_zpow p f hε n
  rw [map_mul, hu, mul_assoc, v.isUnit.mul_right_inj, u.isUnit.mul_right_inj,
    TauCeti.WittVector.frobenius_eq_self_iff]
  simp only [show (isUnit_map_mu p f hε).unit ^ n = u from rfl, u.isUnit.mul_right_inj]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz, fun _ hw ↦
    TauCeti.WittVector.padicConstants_injective (hw.trans hz.symm)⟩, ExistsUnique.exists⟩

end TauCeti.Perfectoid
