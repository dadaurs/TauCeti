/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturationGraded
public import TauCeti.Algebra.Ring.QInteger

/-!
# Prime and prism reduction of a q-oriented Nygaard grade

Suppose the parameter has Frobenius `q ↦ q^p` and the prism generator
is `[p]_q`. On each graded piece the parameter acts by one, so the prism
generator acts as p. For a transversal prism, reduction
modulo either ideal therefore gives isomorphic grades of the image
filtrations.
-/

public noncomputable section

open Ideal

namespace TauCeti.Prismatic.Nygaard

open QCrys

variable {B : Type*} [CommRing B] {φ : B →+* B} {q : B} {p : ℕ}
  (hq : φ q = q ^ p) (n : ℕ)

local notation "d" => qInteger q p
local notation "J" => span {d}
local notation "N" => fil φ J 1
local notation "G" => gr φ J n

include hq

/-- The q-parameter becomes one in the first quotient. -/
theorem mk_q_eq_one : Ideal.Quotient.mk N q = 1 := by
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, fil_one, Ideal.mem_comap,
    map_sub, map_one, hq, ← qInteger_mul_sub_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The q-integer and the prime have identical images in the first quotient. -/
theorem mk_qInteger_eq_natCast : Ideal.Quotient.mk N d = p := by
  rw [map_qInteger, mk_q_eq_one hq, qInteger_one_left]

/-- Equality of the two actions, including on non-principal graded modules. -/
theorem qInteger_pow_smul_gr (r : ℕ) (x : G) : d ^ r • x = (p : B) ^ r • x := by
  have hd : d ^ r - (p : B) ^ r ∈ N := by
    rw [← Ideal.Quotient.eq, map_pow, mk_qInteger_eq_natCast hq, map_pow, map_natCast]
  rw [← sub_eq_zero, ← sub_smul]
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change (d ^ r - (p : B) ^ r) * (y : B) ∈ fil φ J (n + 1)
    rw [mul_comm]
    exact mul_mem_fil y.property hd

/-- Equivalence of the adic filtrations on every Nygaard grade. -/
theorem qInteger_pow_smul_top_gr (r : ℕ) :
    (J ^ r : Ideal B) • (⊤ : Submodule B G) =
      (span {(p : B)} ^ r : Ideal B) • (⊤ : Submodule B G) := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul]
  ext x
  simp only [Submodule.mem_smul_pointwise_iff_exists, qInteger_pow_smul_gr hq n]

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.IsTransversal

open QCrys Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B]
  {P : Prism p B} (hP : P.IsTransversal) {q : B}
  (hq : DeltaRing.frobenius p B q = q ^ p)
  (hd : P.ideal = span {qInteger q p})

local notation "J" => Prism.ideal P
local notation "D" => span {(p : B)}
local notation "N" => fil (DeltaRing.frobenius p B) J

/-- The grades of the two image filtrations have the same representatives. -/
def nygaardImageGradeEquiv (r n : ℕ) :
    nygaardImageGrade P (J ^ r) n ≃ₗ[B] nygaardImageGrade P (D ^ r) n :=
  (hP.nygaardGrModIdeal r n).symm.trans
    ((Submodule.quotEquivOfEq _ _ (by rw [hd]; exact qInteger_pow_smul_top_gr hq n r)).trans
      (hP.nygaardGrModPrime r n))

theorem nygaardImageGradeEquiv_mk (r n : ℕ) (x : N n) :
    hP.nygaardImageGradeEquiv hq hd r n
        (Submodule.Quotient.mk (stepReduction (J ^ r) (N n) x)) =
      Submodule.Quotient.mk (stepReduction (D ^ r) (N n) x) := by
  rw [← hP.nygaardGrModIdeal_mk, nygaardImageGradeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  exact hP.nygaardGrModPrime_mk _ _ x

end TauCeti.Prism.IsTransversal
