/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.WittSpecialization

/-!
# Integral cyclotomic eigenlines after inverting the cyclotomic parameter

Inside the Witt vectors of the field the eigenvectors for the twisted period
generate the image of the localization at `μ`, for every integral twist.
-/

public section

noncomputable section

open WittVector

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S k : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [PerfectRing k p] (f : S →+* k) {ε : S} (hε : f ε ≠ 1)

omit [CharP S p] [PerfectRing S p] [PerfectRing k p] in
/-- The integral specialization after inverting the cyclotomic parameter. -/
def muWittMap : Localization.Away (mu p ε) →+* WittVector p k :=
  IsLocalization.Away.lift _ (isUnit_map_mu p f hε)

omit [CharP S p] [PerfectRing S p] [PerfectRing k p] in
@[simp]
theorem muWittMap_comp :
    (muWittMap p f hε).comp (algebraMap (WittVector p S) (Localization.Away (mu p ε))) =
      WittVector.map f :=
  IsLocalization.Away.lift_comp _ _

omit [CharP S p] [PerfectRing S p] [PerfectRing k p] in
theorem muWittMap_zpow (n : ℤ) :
    muWittMap p f hε (↑((IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (mu p ε)) (mu p ε)).unit ^ n) : Localization.Away (mu p ε)) =
      ↑((isUnit_map_mu p f hε).unit ^ n) := by
  let u := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (mu p ε)) (mu p ε)).unit
  let j := Units.map (muWittMap p f hε).toMonoidHom
  have h : j u = (isUnit_map_mu p f hε).unit := by
    apply Units.ext
    exact RingHom.congr_fun (muWittMap_comp p f hε) (mu p ε)
  exact congrArg Units.val (show j (u ^ n) = (isUnit_map_mu p f hε).unit ^ n by
    rw [map_zpow, h])

/-- After inverting `μ` the integral eigenline generates exactly the image of the
localized coefficient ring, as submodules of the common Witt extension. -/
theorem span_frobenius_eq_map_xiTilde_zpow_mul (n : ℤ) :
    letI := (muWittMap p f hε).toAlgebra
    Submodule.span (Localization.Away (mu p ε))
        {x : WittVector p k | WittVector.frobenius x =
          (↑((isUnit_map_xiTilde p f hε).unit ^ n) : WittVector p k) * x} =
      LinearMap.range (Algebra.linearMap (Localization.Away (mu p ε)) (WittVector p k)) := by
  let D := Localization.Away (mu p ε)
  let := (muWittMap p f hε).toAlgebra
  let a := algebraMap (WittVector p S) D
  let u := (IsLocalization.Away.algebraMap_isUnit (S := D) (mu p ε)).unit
  let b := (isUnit_map_mu p f hε).unit ^ n
  have hu : algebraMap D (WittVector p k) (↑(u ^ n) : D) = b := muWittMap_zpow p f hε n
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨z, hz, -⟩ := (frobenius_eq_map_xiTilde_zpow_mul_iff p f hε n x).mp hx
    refine ⟨↑(u ^ n) * a (TauCeti.WittVector.padicConstants p S z), ?_⟩
    rw [Algebra.linearMap_apply, map_mul, hu]
    have hc : algebraMap D (WittVector p k) (a (TauCeti.WittVector.padicConstants p S z)) =
        TauCeti.WittVector.padicConstants p k z :=
      (RingHom.congr_fun (muWittMap_comp p f hε) _).trans
        (TauCeti.WittVector.map_padicConstants f z)
    rw [hc]
    exact hz
  · rintro _ ⟨y, rfl⟩
    have h : (Algebra.linearMap D (WittVector p k)) y =
        (y * ↑((u ^ n)⁻¹)) • (b : WittVector p k) := by
      rw [Algebra.smul_def, ← hu, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
      rfl
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (frobenius_map_mu_zpow p f hε n))

end TauCeti.Perfectoid
