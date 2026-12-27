/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFactorialRegular
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.Perfection

-- Use the defining scalar action for the residue basis.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation
import all TauCeti.RingTheory.Prismatic.NygaardCoordinateWeights

/-!
# Frobenius on the quantum divided monomials

Bhatt–Scholze (10). Derive the diagonal calculation, with coefficients
in the original base, from the monomial relations in a transversal
prism. The coefficient at an individual index is retained.
-/

public noncomputable section

open Ideal

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {p : ℕ} [NeZero p] {A : Type*} [CommRing A] {ψ : A →+* A}
  (Y : Perfection A p) (hY : ∀ n, ψ (Y.val n) = Y.val n ^ p)

include hY in
theorem frobenius_value (i : exponents p) :
    ψ (value Y i) = value Y (scale p i) := by
  obtain ⟨n, a, rfl⟩ := exists_fraction p i
  rw [value_fraction, map_pow, hY, ← pow_mul]
  have he : scale p (fraction p n a) = fraction p n (p * a) := by
    change p • fraction p n a = _
    rw [fraction_eq_nsmul p n a, ← mul_smul, ← fraction_eq_nsmul]
  rw [he, value_fraction]

end TauCeti.Prismatic.Nygaard.Coordinate

universe v

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R A : Type v} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  (f : Hom P Q) (d : P.Orientation) (ht : Q.IsTransversal)
  {q : R} (hq : DeltaRing.frobenius p R q = q ^ p) (hd : d.gen = QCrys.qInteger q p)
  {u : exponents p → A} (Y : Perfection A p)
  (hu : ∀ i, qFactorial (f q) (weight i) * u i = value Y i)

local notation "φ" => DeltaRing.frobenius p R
local notation "ψ" => DeltaRing.frobenius p A
local notation "δ" => d.map f
local notation "K" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen δ)))

include ht in
/-- Every compatible root system in a transversal prism is Frobenius stable. -/
theorem frobenius_roots (n : ℕ) : ψ (Y.val n) = Y.val n ^ p := by
  have hc : IsDerivedComplete (span {(p : A)}) A := Q.isDerivedComplete.of_le le_sup_left
  have : IsHausdorff (span {(p : A)}) A :=
    hc.isHausdorff_span_singleton_of_isSMulRegular ht.isLeftRegular_natCast
  refine (IsHausdorff.eq_iff_smodEq (I := span {(p : A)})).mpr fun m ↦ ?_
  rw [TauCeti.sModEq_span_singleton_pow_iff, ← pow_pow_of_succ_pow_eq Y.property n m,
    map_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  exact (pow_dvd_pow _ m.le_succ).trans
    (dvd_sub_pow_of_dvd_sub ((DeltaRing.isFrobeniusLift_frobenius p A).dvd_sub_pow _) m)

include ht hq hd hu in
theorem frobenius_coordinate (i : exponents p) :
    ∃ c : Rˣ, ψ (u i) = (δ).gen ^ weight i * (f c * u (scale p i)) := by
  obtain ⟨c, hc⟩ := split_qFactorial_scale hq (isUnit_qInteger_of_not_dvd P d hq hd) i
  have hq' : ψ (f q) = f q ^ p := by rw [← f.map_frobenius, hq, map_pow]
  have hd' : (δ).gen = QCrys.qInteger (f q) p := by
    change f d.gen = _
    rw [hd, QCrys.map_qInteger]
  have he := congrArg f hc
  rw [map_qFactorial, map_mul, map_pow, map_mul, f.map_frobenius, map_qFactorial, ← hd] at he
  refine ⟨c, ?_⟩
  apply (regular_frobenius_qFactorial δ ht hq' hd' (weight i)).left
  change ψ (qFactorial (f q) (weight i)) * ψ (u i) =
    ψ (qFactorial (f q) (weight i)) * (f d.gen ^ weight i * (f c * u (scale p i)))
  rw [← map_mul, hu, frobenius_value Y (frobenius_roots ht Y), ← hu, he]
  ac_rfl

attribute [local instance] weightResidueAlgebra

include ht hq hd hu in
/-- Ordinary basis data on the residue fibre and the monomial equations
suffice for the diagonal input to the completed comparison. -/
theorem exists_coordinate_diagonal [Algebra R A] (hf : f.toRingHom = algebraMap R A)
    {e : R} (he : φ e = d.gen)
    (hi : LinearIndependent (R ⧸ K) (fun i ↦ Ideal.Quotient.mk J (u i)))
    (hs : Submodule.span (R ⧸ K) (Set.range (fun i ↦ Ideal.Quotient.mk J (u i))) = ⊤) :
    ∃ c, f.DiagonalBasis d e weight u (scale p) c := by
  choose c hc using f.frobenius_coordinate d ht hq hd Y hu
  exact ⟨c, hf, he, hi, hs, hc⟩

end TauCeti.Prism.Hom
