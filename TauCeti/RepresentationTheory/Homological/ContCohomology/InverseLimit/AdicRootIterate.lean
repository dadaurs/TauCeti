/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicRootShift

/-!
# Iterating the p-th power substitution

The r-fold shift prepends r roots and raises the initial parameter to
the power p^r. The composite substitution on the full tower gives an
identification of derived continuous complexes for all r, including zero.
-/

public noncomputable section

namespace PadicInt.AdicRoots

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R} (u : AdicRoots p I)

omit [Fact p.Prime] in
theorem iterate_shift_zero (r : ℕ) : (shift^[r] u).q 0 = u.q 0 ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', shift_zero, ih, ← pow_mul, pow_succ]

omit [Fact p.Prime] in
theorem iterate_shift_add (r n : ℕ) : (shift^[r] u).q (n + r) = u.q n := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Nat.add_succ, shift_succ, ih]

end PadicInt.AdicRoots

namespace TauCeti.IntegerLattice

open CategoryTheory PadicInt PadicInt.AdicRoots QTorus DerivedCategory

universe w z

variable {p : ℕ} [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R]
  {I : Ideal R} [IsAdicComplete I R] [t : TopologicalSpace R]
  (u : AdicRoots p I) (ht : t = I.adicTopology) (hI : I.FG) [T2Space R]
  [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

/-- The composite of the successive substitutions on derived continuous cochains. -/
def rootDerivedIterate (r : ℕ) :
    rootDerivedCochains d (AdicRoots.shift^[r] u) ht hI ≅ rootDerivedCochains d u ht hI := by
  induction r with
  | zero => exact Iso.refl _
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact rootDerivedShift d _ ht hI ≪≫ ih

/-- The logarithmic q-complex after division by the relative p^r-th parameter. -/
def logComplexIterate (r : ℕ) {b : R} (hr : IsRegular ((u.q 0 : R) - 1)) (hb : IsRegular b)
    (he : ((u.q 0 : R) - 1) * b = (↑(u.q 0 ^ (p ^ r)) : R) - 1) :
    (principalDecalage hb).obj (Q.obj (completedLogComplex I (u.q 0) (Fin d))) ≅
      Q.obj (completedLogComplex I (u.q 0 ^ (p ^ r)) (Fin d)) := by
  have e : ((u.q 0 : R) - 1) * b = ((AdicRoots.shift^[r] u).q 0 : R) - 1 := by
    rw [iterate_shift_zero, he]
  have hs : IsRegular (((AdicRoots.shift^[r] u).q 0 : R) - 1) := e ▸ hr.mul hb
  rw [← u.iterate_shift_zero]
  exact (principalDecalage hb).mapIso (rootDerivedComparison d u ht hI hr).symm ≪≫
    (principalDecalageMulIso hr hb).app _ ≪≫
    (principalDecalageCongr (hr.mul hb) hs e).app _ ≪≫
    (principalDecalage hs).mapIso (rootDerivedIterate d u ht hI r).symm ≪≫
    rootDerivedComparison d _ ht hI hs

end TauCeti.IntegerLattice
