/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Basic

/-!
# Algebra structure on the Nygaard graded ring

The associated graded construction for a possibly noncommutative ring
supplies a ring. Over a commutative base the homogeneous products commute.
For the Nygaard filtration this gives the canonical algebra over the first
Nygaard quotient, with an explicit scalar formula in every degree.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open AlgFiltration

variable {B : Type*} [CommRing B] (φ : B →+* B) (J : Ideal B)

local notation "N" => filtration φ J

theorem associatedGraded_mul_comm (x y : (N).AssociatedGraded) :
    x * y = y * x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x z hx hz => rw [add_mul, mul_add, hx, hz]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => rw [mul_add, add_mul, hy, hz]
    | of j y =>
      induction x using QuotientAddGroup.induction_on with | H x =>
      induction y using QuotientAddGroup.induction_on with | H y =>
      simp only [of_mk_mul_of_mk, mul_comm (x : B) (y : B)]
      exact of_mk_eq_of_mk (Nat.add_comm i j) _ _ _

/-- The Nygaard graded ring is commutative for every endomorphism of a commutative ring. -/
scoped instance instCommRingAssociatedGraded : CommRing (N).AssociatedGraded :=
  { (N).instRingAssociatedGraded with mul_comm := associatedGraded_mul_comm φ J }

/-- The first Nygaard quotient acts through homogeneous degree zero. -/
def firstToGraded : (B ⧸ fil φ J 1) →+* (N).AssociatedGraded :=
  (N).quotientToAssociatedGraded.comp
    (Ideal.quotEquivOfEq (show fil φ J 1 = (N).ideal 1 by rw [filtration_ideal])).toRingHom

theorem firstToGraded_mk (x : B) :
    firstToGraded φ J (Ideal.Quotient.mk _ x) =
      DirectSum.of (N).GradedPiece 0
        ((⟨x, by simp⟩ : (N).ideal 0) : (N).GradedPiece 0) := by
  simp [firstToGraded]

theorem firstToGraded_injective : Function.Injective (firstToGraded φ J) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [firstToGraded_mk, of_mk_eq_zero_iff] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, ← filtration_ideal]
  exact hx

/-- Restrict scalars to the first quotient on the whole graded ring. -/
scoped instance instAlgebraAssociatedGraded :
    Algebra (B ⧸ fil φ J 1) (N).AssociatedGraded :=
  (firstToGraded φ J).toAlgebra

theorem smul_of_mk (a : B) (n : ℕ) (x : (N).ideal n) :
    Ideal.Quotient.mk (fil φ J 1) a •
        DirectSum.of (N).GradedPiece n (x : (N).GradedPiece n) =
      DirectSum.of (N).GradedPiece n
        ((⟨a * x, ((N).ideal n).mul_mem_left a x.property⟩ : (N).ideal n) :
          (N).GradedPiece n) := by
  rw [Algebra.smul_def]
  change firstToGraded φ J _ * _ = _
  rw [firstToGraded_mk, of_mk_mul_of_mk]
  exact of_mk_eq_of_mk (Nat.zero_add n) _ _ _

end TauCeti.Prismatic.Nygaard
