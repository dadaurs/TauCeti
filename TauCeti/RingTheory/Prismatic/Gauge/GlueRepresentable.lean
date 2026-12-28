/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.GlueEvaluation
public import TauCeti.RingTheory.Prismatic.Gauge.GlueFree
public import TauCeti.RingTheory.Prismatic.Gauge.GradedHom
import TauCeti.RingTheory.Prismatic.Gauge.Grading

/-!
# Representability of the ordinary gluing equalizer

In the algebraic diagram model, the line with generator in index s
represents the s-th homogeneous piece. With its standard Frobenius
gluing it represents the kernel of the s-th difference map.
-/

public noncomputable section

universe u

namespace TauCeti.Prismatic.Gauge.line

open Diagram

attribute [local instance] Diagram.reesModule lineModule

variable {W : Type u} [CommRing W] {p : ℕ} (D : Diagram.{u, u} W p) (s : ℤ)

/-- The homogeneous map sending the distinguished generator to x. -/
def extendGraded (x : D.M s) : GradedHom (line W p s) D :=
  ⟨(LinearMap.toSpanSingleton (ReesRing W p) _ (D.incl s x)).comp
    (free W p s).symm.toLinearMap, by
    intro i y
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, free_symm_incl,
      LinearMap.toSpanSingleton_apply, Algebra.smul_def y (monomial W p (s - i)),
      mul_smul, D.algebraMap_smul]
    have h : D.incl s x ∈ D.grade (-s) := by rw [D.grade_neg]; exact ⟨x, rfl⟩
    have hm := D.monomial_smul_grade (s - i) h
    rw [show s - i + -s = -i by omega, D.grade_neg] at hm
    exact (LinearMap.range (D.incl i)).smul_mem y hm⟩

theorem extendGraded_apply (x : D.M s) : (extendGraded D s x).toHom.map s 1 = x := by
  apply DirectSum.of_injective (β := D.M) s
  change D.incl s _ = D.incl s x
  rw [GradedHom.incl_toHom_map]
  change (free W p s).symm ((line W p s).incl s 1) • D.incl s x = _
  rw [free_symm_incl, sub_self, monomial_zero, one_smul, one_smul]

/-- The free line represents evaluation in a given filtration index. -/
def homEquivPiece : Diagram.Hom (line W p s) D ≃ D.M s where
  toFun f := f.map s 1
  invFun x := (extendGraded D s x).toHom
  left_inv _ := hom_ext (extendGraded_apply D s _)
  right_inv := extendGraded_apply D s

theorem homEquivPiece_apply (f : Diagram.Hom (line W p s) D) :
    homEquivPiece D s f = f.map s 1 := by rfl

variable {D} {T U : Type u} [AddCommGroup T] [Module W T] [AddCommGroup U] [Module W U]
  {σ : W ≃+* W} (G : D.Gluing σ T U)

/-- Equalizer of the weight-s difference as a set of maps of algebraic F-gauges. -/
def homEquivKernel :
    {f : Diagram.Hom (line W p s) D // f.Respects (gluing p s σ 1) G} ≃
      (G.difference s).ker :=
  (homEquivPiece D s).subtypeEquiv (fun f ↦ respects_iff_mem_ker G f)

end TauCeti.Prismatic.Gauge.line
