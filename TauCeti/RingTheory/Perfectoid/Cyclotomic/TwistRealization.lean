/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.RankOneRealization
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.WittSpecialization
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.InvertedTwist

/-!
# Étale realization of cyclotomic Breuil–Kisin–Fargues twists

For the twist with Frobenius multiplier `φ(ξ) ^ (-n)`, the invariant generator
in the specialized Witt module is `μ ^ n` times the original basis vector.
This identifies the underlying integral module after a choice of cyclotomic parameter.
No Galois action is assumed.
-/

public section

noncomputable section

open CategoryTheory WittVector

universe u

namespace TauCeti.Perfectoid

open BKFModule

variable (p : ℕ) [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] (f : S →+* k) {ε : S} (hε : f ε ≠ 1)

/-- Specialization transports every integral power of the shifted generator. -/
theorem map_twist_multiplier (n : ℤ) :
    xiTildeWittMap p f hε
        (↑((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (xiTilde p ε))
          (xiTilde p ε)).unit ^ n) : Localization.Away (xiTilde p ε)) =
      ↑((isUnit_map_xiTilde p f hε).unit ^ n) := by
  let j := xiTildeWittMap p f hε
  let u := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (xiTilde p ε)) (xiTilde p ε)).unit
  have h : Units.map j.toMonoidHom u = (isUnit_map_xiTilde p f hε).unit := by
    apply Units.ext
    exact RingHom.congr_fun (xiTildeWittMap_comp p f hε) (xiTilde p ε)
  exact congrArg Units.val (show Units.map j.toMonoidHom (u ^ n) =
    (isUnit_map_xiTilde p f hε).unit ^ n by rw [map_zpow, h])

/-- On the cyclotomic twist of degree `n`, the integral realization has the basis
`μ ^ n` in the coordinate of the original BKF generator. -/
theorem exists_etaleRealization_twist_equiv (n : ℤ) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let M := twist WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S) (xiTilde p ε) n
    ∃ e : ℤ_[p] ≃ₗ[ℤ_[p]] (etaleRealization j hj).obj M, ∀ z,
      etaleRealizationι j hj M (e z) =
        rankOneSpecialization (j.comp (algebraMap (WittVector p S)
          (Localization.Away (xiTilde p ε))))
          (TauCeti.WittVector.padicConstants p k z * ↑((isUnit_map_mu p f hε).unit ^ n)) := by
  let u := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (xiTilde p ε)) (xiTilde p ε)).unit
  refine exists_etaleRealization_rankOne_equiv (p : WittVector p S) (u ^ (-n))
    (xiTildeWittMap p f hε) (xiTildeWittMap_frobenius p f hε)
    ((isUnit_map_mu p f hε).unit ^ n) ?_
  rw [frobenius_map_mu_zpow p f hε, map_twist_multiplier p f hε, zpow_neg, mul_comm,
    ← mul_assoc,
    Units.inv_mul, one_mul]

/-- In the standard BKF coordinate, the image of the integral étale realization of
the twist is precisely the corresponding scalar Frobenius eigenline. -/
theorem range_etaleRealization_twist (n : ℤ) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let M := twist WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S) (xiTilde p ε) n
    let t := rankOneSpecialization (j.comp (algebraMap (WittVector p S)
      (Localization.Away (xiTilde p ε))))
    Set.range (fun x ↦ t.symm (etaleRealizationι j hj M x)) =
      {w : WittVector p k | WittVector.frobenius w =
        (↑((isUnit_map_xiTilde p f hε).unit ^ n) : WittVector p k) * w} := by
  intro j hj M t
  obtain ⟨e, he⟩ := exists_etaleRealization_twist_equiv p f hε n
  ext w
  refine Iff.trans ?_ (frobenius_eq_map_xiTilde_zpow_mul_iff p f hε n w).symm
  have h (z : ℤ_[p]) : t.symm (etaleRealizationι j hj M (e z)) =
      (↑((isUnit_map_mu p f hε).unit ^ n) : WittVector p k) *
        TauCeti.WittVector.padicConstants p k z :=
    (congrArg t.symm (he z)).trans ((t.symm_apply_apply _).trans (mul_comm _ _))
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := e.surjective x
    refine ⟨z, (h z).symm, fun y hy ↦ ?_⟩
    exact e.injective (((etaleModule j hj).obj M).fixedVectorsι_injective _
      TauCeti.WittVector.frobenius_padicConstants (t.symm.injective ((h y).trans hy)))
  · rintro ⟨z, hz, -⟩
    exact ⟨e z, (h z).trans hz⟩

/-- Inverting `μ` identifies the span of the invariant lattice with the original
rank-one lattice, inside the common integral Witt extension. -/
theorem span_etaleRealization_twist (n : ℤ) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let M := twist WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S) (xiTilde p ε) n
    let t := rankOneSpecialization (j.comp (algebraMap (WittVector p S)
      (Localization.Away (xiTilde p ε))))
    letI := (muWittMap p f hε).toAlgebra
    Submodule.span (Localization.Away (mu p ε))
        (Set.range (fun x ↦ t.symm (etaleRealizationι j hj M x))) =
      LinearMap.range (Algebra.linearMap (Localization.Away (mu p ε)) (WittVector p k)) := by
  let := (muWittMap p f hε).toAlgebra
  exact (congrArg (Submodule.span (Localization.Away (mu p ε)))
    (range_etaleRealization_twist p f hε n)).trans
      (span_frobenius_eq_map_xiTilde_zpow_mul p f hε n)

end TauCeti.Perfectoid
