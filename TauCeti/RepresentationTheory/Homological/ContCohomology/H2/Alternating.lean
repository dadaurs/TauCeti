/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Alternating evaluation of continuous two-classes

A coboundary with trivial coefficients takes equal values on a commuting
pair in either order. On a commutative monoid the difference is biadditive
in the two inputs, and its kernel consists of the symmetric cocycles.
-/

public noncomputable section

namespace TauCeti.ContCohomology

variable {G M : Type*} [CommMonoid G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (ht : ∀ (g : G) (m : M), g • m = m)

/-- Alternating evaluation on a pair, as a homomorphism on cohomology. -/
def H2.alternate (g h : G) : H2 G M →+ M :=
  QuotientAddGroup.lift _
    { toFun := fun z : Z2 G M ↦ z.val (g, h) - z.val (h, g)
      map_zero' := sub_self _
      map_add' := fun a b ↦ add_sub_add_comm (a.val (g, h)) _ _ _ }
    (by
      intro z hz
      obtain ⟨c, -, hc⟩ := mem_B2_iff'.mp (AddSubgroup.mem_addSubgroupOf.mp hz)
      change z.val (g, h) - z.val (h, g) = 0
      rw [← hc, ← hc, ht, ht, mul_comm g h]
      abel)

@[simp]
theorem H2.alternate_mk (z : Z2 G M) (g h : G) :
    H2.alternate ht g h (z : H2 G M) = z.val (g, h) - z.val (h, g) := (rfl)

@[simp]
theorem H2.alternate_self (x : H2 G M) (g : G) : H2.alternate ht g g x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ z => rw [H2.alternate_mk, sub_self]

theorem H2.alternate_swap (x : H2 G M) (g h : G) :
    H2.alternate ht g h x = -H2.alternate ht h g x := by
  induction x using QuotientAddGroup.induction_on with
  | _ z => rw [H2.alternate_mk, H2.alternate_mk, neg_sub]

theorem H2.alternate_mul_left (x : H2 G M) (g h j : G) :
    H2.alternate ht (g * h) j x = H2.alternate ht g j x + H2.alternate ht h j x := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    simp only [H2.alternate_mk]
    have hc := (mem_Z2_iff.mp z.property).2
    have a := hc g h j
    have b := hc j g h
    have c := hc g j h
    rw [ht, mul_comm h j] at a
    rw [ht, mul_comm j g] at b
    rw [ht] at c
    rw [eq_sub_of_add_eq a, eq_sub_of_add_eq' b, eq_sub_of_add_eq' c.symm]
    abel

theorem H2.alternate_mul_right (x : H2 G M) (g h j : G) :
    H2.alternate ht g (h * j) x = H2.alternate ht g h x + H2.alternate ht g j x := by
  rw [H2.alternate_swap ht x g, H2.alternate_mul_left,
    H2.alternate_swap ht x h, H2.alternate_swap ht x j, neg_add, neg_neg, neg_neg]

theorem H2.continuous_alternate (x : H2 G M) :
    Continuous fun q : G × G ↦ H2.alternate ht q.1 q.2 x := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    have hc := (mem_Z2_iff.mp z.property).1
    exact hc.sub (hc.comp continuous_swap)

end TauCeti.ContCohomology
