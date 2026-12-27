/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.DividedDual
public import TauCeti.Algebra.Category.KisinModule.HeightReduction
public import TauCeti.RingTheory.Perfectoid.BreuilKisinFargues.Minuscule

/-!
# The two integral operators of a minuscule Breuil–Kisin–Fargues module

The image bound gives an integral divided inverse to Frobenius. The operators become
an exact two-periodic sequence on the divisor of the twisted period. The two extreme
rank-one objects have respectively zero kernel and a free rank-one kernel on this divisor.
-/

public section

noncomputable section

open CategoryTheory WittVector Module

namespace TauCeti.Perfectoid.MinusculeBKFModule

universe u

variable {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] [CharP S p] [PerfectRing S p] {ε : S}
  (M : MinusculeBKFModule p ε)

/-- The integral map from the lattice to its Frobenius pullback given by dividing the
twisted period by the linearized Frobenius. -/
abbrev verschiebung :=
  M.obj.dividedInverse (pow_mem (xiTilde_mem_nonZeroDivisors p ε) 1)
    (KisinModule.heightLE_iff.mp M.property)

@[simp]
theorem linearization_verschiebung (x : M.obj) :
    M.obj.linearization.hom (M.verschiebung x) = xiTilde p ε • x := by
  rw [verschiebung, KisinModule.linearization_dividedInverse, pow_one]

@[simp]
theorem verschiebung_linearization
    (y : (ModuleCat.extendScalars frobenius).obj M.obj.toModuleCat) :
    M.verschiebung (M.obj.linearization.hom y) = xiTilde p ε • y := by
  rw [verschiebung, KisinModule.dividedInverse_linearization, pow_one]

/-- The transpose of Verschiebung gives the integral twisted dual Frobenius. -/
theorem dual_frobenius_eq (f : Dual (WittVector p S) M.obj) :
    (dual M).obj.frobenius f = M.verschiebung.dualMap
      ((ModuleCat.extendScalarsHomEquivSemilinearMap frobenius M.obj.toModuleCat
        (ModuleCat.of (WittVector p S) (WittVector p S))).symm
          (frobenius.toSemilinearMap.comp f)).hom :=
  M.obj.twistedDual_eq_dualMap_dividedInverse (xiTilde_mem_nonZeroDivisors p ε)
    (KisinModule.heightLE_iff.mp M.property) f

/-- The cokernel of integral Frobenius identifies with the kernel on the divisor. -/
def cokernelEquivKer :
    (M.obj ⧸ LinearMap.range M.obj.linearization.hom) ≃ₗ[WittVector p S]
      LinearMap.ker (QuotSMulTop.map (xiTilde p ε) M.obj.linearization.hom) :=
  QuotSMulTop.quotientRangeEquivKerMap (M.obj.dividedInverse_injective
    (pow_mem (xiTilde_mem_nonZeroDivisors p ε) 1) (KisinModule.heightLE_iff.mp M.property))
    (M.obj.linearization_injective (xiTilde_mem_nonZeroDivisors p ε))
    M.linearization_verschiebung M.verschiebung_linearization

@[simp]
theorem cokernelEquivKer_apply_mk (x : M.obj) :
    (M.cokernelEquivKer (Submodule.Quotient.mk x) : QuotSMulTop (xiTilde p ε)
      ((ModuleCat.extendScalars frobenius).obj M.obj.toModuleCat)) =
      Submodule.Quotient.mk (M.verschiebung x) :=
  QuotSMulTop.quotientRangeEquivKerMap_apply_mk _ _ _ _ x

/-- On the unit object the reduced linearization has trivial kernel. -/
theorem ker_reduction_unit :
    LinearMap.ker (QuotSMulTop.map (xiTilde p ε) (unit p ε).obj.linearization.hom) = ⊥ := by
  have : Subsingleton ((unit p ε).obj ⧸ LinearMap.range (unit p ε).obj.linearization.hom) := by
    rw [range_linearization_unit]
    infer_instance
  exact Submodule.subsingleton_iff_eq_bot.mp
    (unit p ε).cokernelEquivKer.surjective.subsingleton

/-- On the twist the reduced kernel is a copy of the coordinate ring of the divisor. -/
def kerReductionTwistEquiv :
    LinearMap.ker (QuotSMulTop.map (xiTilde p ε) (twist p ε).obj.linearization.hom) ≃ₗ[WittVector p S]
      (WittVector p S ⧸ Ideal.span {xiTilde p ε}) :=
  (twist p ε).cokernelEquivKer.symm.trans (Submodule.quotEquivOfEq _ _ range_linearization_twist)

end TauCeti.Perfectoid.MinusculeBKFModule
