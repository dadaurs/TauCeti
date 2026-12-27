/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSaturationCoordinates

/-!
# Reduced coordinates for the q-oriented filtration

For a transversal prism with a q-orientation, a finite basis over a
coefficient algebra on a Nygaard grade gives the same coordinate formulas
on both families of thickenings.
-/

public noncomputable section

open Ideal

namespace TauCeti.Prism.IsTransversal

open QCrys Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B]
  {P : Prism p B} (hP : P.IsTransversal) {q : B}
  (hq : DeltaRing.frobenius p B q = q ^ p)
  (hd : P.ideal = span {qInteger q p})

local notation "J" => Prism.ideal P
local notation "D" => span {(p : B)}
local notation "N" => fil (DeltaRing.frobenius p B) J

variable {S ι : Type*} [CommRing S] [Algebra B S] [Finite ι] {n : ℕ}
  [Module S (gr (DeltaRing.frobenius p B) P.ideal n)]
  [IsScalarTower B S (gr (DeltaRing.frobenius p B) P.ideal n)]
  (b : Module.Basis ι S (gr (DeltaRing.frobenius p B) P.ideal n))

/-- Coordinates in the image grade after reduction modulo a power of p. -/
def nygaardGrPrimeCoordinates (r : ℕ) :
    nygaardImageGrade P (D ^ r) n ≃ₗ[B] (ι → S ⧸ span {(p : S)} ^ r) :=
  (hP.nygaardGrModPrime r n).symm.trans (primeCoordinatesEquiv (B := B) b p r)

/-- Coordinates in the image grade after reduction modulo a power of the prism ideal. -/
def nygaardGrIdealCoordinates (r : ℕ) :
    nygaardImageGrade P (J ^ r) n ≃ₗ[B] (ι → S ⧸ span {(p : S)} ^ r) :=
  (hP.nygaardImageGradeEquiv hq hd r n).trans (hP.nygaardGrPrimeCoordinates b r)

theorem nygaardGrPrimeCoordinates_mk (r : ℕ) (x : N n) (i : ι) :
    hP.nygaardGrPrimeCoordinates b r
        (Submodule.Quotient.mk (stepReduction (D ^ r) (N n) x)) i =
      Ideal.Quotient.mk (span {(p : S)} ^ r) (b.equivFun (Submodule.Quotient.mk x) i) := by
  rw [← hP.nygaardGrModPrime_mk, nygaardGrPrimeCoordinates, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, primeCoordinatesEquiv_mk]

theorem nygaardGrIdealCoordinates_mk (r : ℕ) (x : N n) (i : ι) :
    hP.nygaardGrIdealCoordinates hq hd b r
        (Submodule.Quotient.mk (stepReduction (J ^ r) (N n) x)) i =
      Ideal.Quotient.mk (span {(p : S)} ^ r) (b.equivFun (Submodule.Quotient.mk x) i) := by
  rw [nygaardGrIdealCoordinates, LinearEquiv.trans_apply, nygaardImageGradeEquiv_mk,
    nygaardGrPrimeCoordinates_mk]

end TauCeti.Prism.IsTransversal
