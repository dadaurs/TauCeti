/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import TauCeti.Algebra.Category.BKFModule.Basic

/-!
# Breuil–Kisin–Fargues modules with diagonal Frobenius

Given a finite basis of an integral module and a family of units in the coefficient
algebra, take the linearized Frobenius carrying the twisted basis to the ordinary
basis rescaled by these units. This permits integral models of split lattice pairs
with arbitrary weights, including the empty family.
-/

public section

noncomputable section

open CategoryTheory ModuleCat Module

universe u

namespace TauCeti.BKFModule

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] (φ : A →+* A) (ϖ : A)
  {V : ModuleCat.{u} A} {ι : Type*} [Finite ι] (b : Basis ι A V) (d : ι → Lˣ)

/-- The finite free BKF module with diagonal Frobenius multipliers `d i` in the basis `b`. -/
@[expose] def diagonal : BKFModule φ L ϖ :=
  haveI : Module.Free A V := Module.Free.of_basis b
  haveI : Module.Projective A V := Module.Projective.of_basis b
  haveI : Module.Finite A V := Module.Finite.of_basis b
  haveI := Module.finitePresentation_of_projective A V
  of V (Module.free_of_isLocalizedModule (.powers ϖ)
    (LocalizedModule.mkLinearMap (.powers ϖ) V))
    ((ExtendScalars.basis ((algebraMap A L).comp φ) b).equiv
      ((ExtendScalars.basis (algebraMap A L) b).unitsSMul d) (Equiv.refl ι)).toModuleIso

@[simp] theorem diagonal_carrier : (diagonal φ ϖ b d).carrier = V := rfl

theorem isFree_diagonal : isFree φ L ϖ (diagonal φ ϖ b d) := Module.Free.of_basis b

/-- The Frobenius sends each basis vector into its localized eigenline. -/
theorem diagonal_frobenius_basis (i : ι) :
    (diagonal φ ϖ b d).frobenius (b i) =
      (d i : L) • ExtendScalars.oneTmul (algebraMap A L) V (b i) := by
  refine ((diagonal φ ϖ b d).linearization_hom_oneTmul (b i)).symm.trans ?_
  have h := (ExtendScalars.basis ((algebraMap A L).comp φ) b).equiv_apply i
    ((ExtendScalars.basis (algebraMap A L) b).unitsSMul d) (Equiv.refl ι)
  rw [ExtendScalars.basis_apply, Basis.unitsSMul_apply, ExtendScalars.basis_apply] at h
  rw [linearization_hom]
  exact h

end TauCeti.BKFModule
