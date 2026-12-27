/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.WittRootComparison
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.PowerSeries

/-!
# The continuous torus calculation over A_inf

For a primitive system of roots in the tilt of a p-adically complete domain,
the lattice acts on the completed Laurent root tower by the Teichmüller lifts
of the inverse Frobenius iterates. Derived décalage at the cyclotomic period μ
identifies the derived continuous complex with integral logarithmic q-forms.
The input here is the explicit algebraic tower. Identifying geometric
pro-étale cohomology with this model requires a separate comparison.
-/

public noncomputable section

namespace PreTilt.IsPrimitiveRootSystem

open CategoryTheory PadicInt TauCeti TauCeti.Perfectoid TauCeti.IntegerLattice TauCeti.QTorus

universe w z

variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : B)]
  [IsAdicComplete (Ideal.span {(p : B)}) B] {ε : PreTilt B p}
  (h : IsPrimitiveRootSystem ε)

local notation "A" => _root_.WittVector p (PreTilt B p)

/-- The tilt unit underlying the primitive system. -/
def toricUnit : (PreTilt B p)ˣ :=
  (isUnit_untilt_iff.mp (show IsUnit ε.untilt by rw [h.untilt_eq_one]; exact isUnit_one)).unit

theorem toricUnit_val : (h.toricUnit : PreTilt B p) = ε := (rfl)

theorem toricUnit_ne_one : (h.toricUnit : PreTilt B p) ≠ 1 := h.ne_one

theorem toricUnit_complete : IsAdicComplete (Ideal.span {(h.toricUnit : PreTilt B p) - 1})
    (PreTilt B p) :=
  h.isAdicComplete_span_iterate_frobeniusEquiv_symm_sub_one 0

/-- The units acting on Laurent variables at each denominator. -/
abbrev toricRoot (n : ℕ) := (wittAdicRoots p h.toricUnit).q n

theorem toricRoot_val (n : ℕ) : (h.toricRoot n : A) =
    _root_.WittVector.teichmuller p (((frobeniusEquiv (PreTilt B p) p).symm)^[n] ε) := by
  rw [toricRoot, wittAdicRoots_q, wittRoot_apply, toricUnit_val]

theorem toricRoot_sub_one : (h.toricRoot 0 : A) - 1 = mu p ε := by
  rw [toricRoot_val, mu_eq]
  rfl

theorem toricIdeal_eq :
    wittRootIdeal p h.toricUnit = Ideal.span {(p : A), mu p ε} := by
  rw [wittRootIdeal, toricUnit_val, mu_eq]

variable (d : ℕ)

/-- Logarithmic q-forms on the completed integral torus, q = [ε]. -/
abbrev toricLogComplex : CochainComplex (ModuleCat.{0} A) ℤ := by
  have := h.toricUnit_complete
  exact completedLogComplex (wittRootIdeal p h.toricUnit) (h.toricRoot 0) (Fin d)

variable [HasDerivedCategory.{w} (ModuleTower.{0} (_root_.WittVector p (PreTilt B p)))]
  [HasDerivedCategory.{z} (ModuleCat.{0} (_root_.WittVector p (PreTilt B p)))]

/-- Derived continuous cochains of the explicit completed A_inf root tower. -/
abbrev toricDerivedCochains : DerivedCategory (ModuleCat.{0} A) := by
  have := h.toricUnit_complete
  exact wittRootCochains p d h.toricUnit

theorem derivedComplete_toricDerivedCochains :
    derivedComplete (Ideal.span {(p : A), mu p ε}) (h.toricDerivedCochains d) := by
  have := h.toricUnit_complete
  rw [← h.toricIdeal_eq]
  exact derivedComplete_wittRootCochains p d h.toricUnit

variable [IsDomain B]

omit [HasDerivedCategory (ModuleTower.{0} A)] [HasDerivedCategory (ModuleCat.{0} A)] in
include h in
theorem toricMu_regular : IsRegular (mu p ε) := by
  rw [← h.toricRoot_sub_one]
  exact wittAdicRoots_regular p h.toricUnit h.toricUnit_ne_one

/-- Derived décalage of the continuous A_inf lattice complex computes the
logarithmic q-de Rham complex with its signed Laurent differential. -/
def toricDerivedComparison :
    (DerivedCategory.principalDecalage h.toricMu_regular).obj (h.toricDerivedCochains d) ≅
      DerivedCategory.Q.obj (h.toricLogComplex d) := by
  have := h.toricUnit_complete
  have e : DerivedCategory.principalDecalage h.toricMu_regular =
      DerivedCategory.principalDecalage
        (wittAdicRoots_regular p h.toricUnit h.toricUnit_ne_one) := by
    congr 1
    exact h.toricRoot_sub_one.symm
  rw [e]
  exact wittRootComparison p d h.toricUnit h.toricUnit_ne_one

theorem derivedComplete_toricDerivedDecalage :
    derivedComplete (Ideal.span {(p : A), mu p ε})
      ((DerivedCategory.principalDecalage h.toricMu_regular).obj (h.toricDerivedCochains d)) := by
  rw [(derivedComplete _).prop_iff_of_iso (h.toricDerivedComparison d), ← h.toricIdeal_eq]
  have := h.toricUnit_complete
  have : IsAdicComplete (wittRootIdeal p h.toricUnit)
      ((wittRootIdeal p h.toricUnit).extendedIdealCompletion
        (AddMonoidAlgebra A (Fin d → ℤ))) :=
    Ideal.isAdicComplete_extendedIdealCompletion _ (wittRootIdeal_fg p h.toricUnit)
  exact derivedComplete_koszulCochainComplex IsDerivedComplete.of_isAdicComplete _ _

end PreTilt.IsPrimitiveRootSystem
