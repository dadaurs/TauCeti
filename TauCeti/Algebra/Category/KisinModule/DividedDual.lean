/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.DividedInverse
public import TauCeti.Algebra.Category.KisinModule.Duality

/-!
# Twisted duality by transposing the integral divided inverse

The linearization of a functional pulled back along the coefficient Frobenius pairs
with the divided inverse. This recovers the twisted dual without any localization.
-/

public section

open Module
open scoped nonZeroDivisors

namespace TauCeti.KisinModule

universe u

variable {S : Type u} [CommRing S] {σ : S →+* S} {E : S} {h : ℕ}

/-- The Frobenius of the twisted dual is the transpose of the divided inverse
applied to the scalar extension of the original functional. -/
theorem twistedDual_eq_dualMap_dividedInverse (M : KisinModule σ E)
    (hE : E ∈ S⁰) (hM : M.frobenius.HasHeightLE E h) (f : Dual S M) :
    hM.twistedDual hE f =
      (M.dividedInverse (pow_mem hE h) hM).dualMap
        ((ModuleCat.extendScalarsHomEquivSemilinearMap σ M.toModuleCat
          (ModuleCat.of S S)).symm (σ.toSemilinearMap.comp f)).hom := by
  ext x
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem hE h)).mp
  have eq := DFunLike.congr_fun (M.dualMap_linearization_twistedDual hE hM f)
    (M.dividedInverse (pow_mem hE h) hM x)
  rw [LinearMap.dualMap_apply, linearization_dividedInverse, map_smul, LinearMap.smul_apply] at eq
  exact eq

end TauCeti.KisinModule
