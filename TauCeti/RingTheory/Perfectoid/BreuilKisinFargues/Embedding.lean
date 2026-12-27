/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Kisin
public import TauCeti.RingTheory.Perfectoid.BreuilKisinFargues.Minuscule

/-!
# The minuscule subcategory of Breuil–Kisin–Fargues modules

The integral height-one condition is extra structure only on objects. A morphism that
commutes with Frobenius after inverting the twisted cyclotomic period already commutes
with it integrally, since the period acts injectively on every finite free Witt module.
-/

public section

noncomputable section

open CategoryTheory WittVector

namespace TauCeti.Perfectoid.MinusculeBKFModule

universe u

variable (p : ℕ) [Fact p.Prime] {S : Type u} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- Forget the height-one condition and invert the twisted period in the linearization. -/
@[expose] def toBKF :
    MinusculeBKFModule p ε ⥤ TauCeti.BKFModule
      (frobenius : WittVector p S →+* WittVector p S) (Localization.Away (xiTilde p ε)) p :=
  (minuscule p ε).ι ⋙ KisinModule.toBKF frobenius (Localization.Away (xiTilde p ε)) p
    (IsLocalization.Away.algebraMap_isUnit (xiTilde p ε))

instance : (toBKF p ε).Faithful := by
  unfold toBKF
  infer_instance

instance : (toBKF p ε).Full := by
  have : FaithfulSMul (WittVector p S) (Localization.Away (xiTilde p ε)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr <|
      IsLocalization.injective _ (Submonoid.powers_le.mpr (xiTilde_mem_nonZeroDivisors p ε))
  unfold toBKF
  infer_instance

variable {p ε}

/-- The comparison preserves the integral lattice. -/
@[simp]
theorem toBKF_obj_carrier (M : MinusculeBKFModule p ε) :
    ((toBKF p ε).obj M).carrier = M.obj.toModuleCat := (rfl)

/-- On a lattice vector the localized Frobenius is the integral Frobenius followed
by the canonical map into the extension of scalars. -/
theorem toBKF_frobenius_apply (M : MinusculeBKFModule p ε) (m : M.obj) :
    ((toBKF p ε).obj M).frobenius m =
      ModuleCat.ExtendScalars.oneTmul
        (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε))) M.obj.toModuleCat
        (M.obj.frobenius m) := by
  change ((KisinModule.toBKF _ _ _ _).obj M.obj).frobenius m = _
  rw [KisinModule.toBKF_obj_frobenius]
  exact KisinModule.toOverPrismFrobenius_apply _ _ _

end TauCeti.Perfectoid.MinusculeBKFModule
