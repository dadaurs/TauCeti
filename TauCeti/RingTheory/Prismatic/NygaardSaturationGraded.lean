/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturation
public import TauCeti.RingTheory.Prismatic.NygaardSaturationReduction
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Strict reduction for transversal prisms

Reduction modulo powers of either the prism ideal or the prime commutes
with taking the associated graded of the image filtration. These are the
actual quotient maps in every degree.
-/

public noncomputable section

namespace TauCeti.Prism.IsTransversal

open Ideal Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B]
  {P : Prism p B} (hP : P.IsTransversal)

local notation "φ" => DeltaRing.frobenius p B
local notation "J" => Prism.ideal P
local notation "N" => fil φ J
local notation "G" => gr φ J

include hP in
/-- Intersections with every power of the residue prime. -/
theorem natCast_pow_inf_nygaard (r n : ℕ) :
    span {(p : B)} ^ r ⊓ N n = span {(p : B)} ^ r * N n := by
  rw [Ideal.span_singleton_pow]
  refine le_antisymm (fun x hx ↦ ?_) Ideal.mul_le_inf
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hx.1
  have hr := (hP.isLeftRegular_natCast_quotient_nygaard n).pow r
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.isLeftRegular_mk_iff] at hr
  rw [ha]
  exact Ideal.mul_mem_mul (mem_span_singleton_self _) (hr a (ha ▸ hx.2))

/-- The graded module of the images of successive steps in the quotient by `I`. -/
abbrev nygaardImageGrade (P : Prism p B) (I : Ideal B) (n : ℕ) :=
  let F := fun i ↦ Ideal.map (Ideal.Quotient.mk I) (fil (DeltaRing.frobenius p B) P.ideal i)
  (F n) ⧸ Submodule.comap (F n).subtype (F (n + 1))

/-- Strict reduction of the Nygaard filtration modulo `J^r`. -/
def nygaardGrModIdeal (r n : ℕ) :
    (G n ⧸ (J ^ r : Ideal B) • (⊤ : Submodule B (G n))) ≃ₗ[B]
      nygaardImageGrade P (J ^ r) n :=
  gradeReductionEquiv _ (N n) (N (n + 1)) (fil_antitone n.le_succ) (hP.ideal_pow_inf_nygaard r n)

/-- Strict reduction of the Nygaard filtration modulo `p^r`. -/
def nygaardGrModPrime (r n : ℕ) :
    (G n ⧸ (span {(p : B)} ^ r : Ideal B) • (⊤ : Submodule B (G n))) ≃ₗ[B]
      nygaardImageGrade P (span {(p : B)} ^ r) n :=
  gradeReductionEquiv _ (N n) (N (n + 1)) (fil_antitone n.le_succ) (hP.natCast_pow_inf_nygaard r n)

theorem nygaardGrModIdeal_mk (r n : ℕ) (x : N n) :
    hP.nygaardGrModIdeal r n (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (stepReduction (J ^ r) (N n) x) :=
  by rw [nygaardGrModIdeal, gradeReductionEquiv_mk]

theorem nygaardGrModPrime_mk (r n : ℕ) (x : N n) :
    hP.nygaardGrModPrime r n (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (stepReduction (span {(p : B)} ^ r) (N n) x) :=
  by rw [nygaardGrModPrime, gradeReductionEquiv_mk]

end TauCeti.Prism.IsTransversal
