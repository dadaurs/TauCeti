/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ReductionDiagram
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Extension of scalars and reduction

If `J` is extended from `I`, reduction modulo `J` after scalar extension
agrees with scalar extension after reduction modulo `I`. The isomorphism
is natural in the algebra. This concerns ordinary tensor products.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} {J : Ideal S} (h : I.map (algebraMap R S) = J)

include h in
theorem map_includeRight_eq (A : CommAlgCat.{w} R) :
    (I.map (algebraMap R A)).map
      (Algebra.TensorProduct.includeRightRingHom (R := R) (A := S)) =
      J.map (algebraMap S (S ⊗[R] A)) := by
  rw [← h, Ideal.map_map, Ideal.map_map]
  exact congrArg (fun f ↦ I.map f)
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap).symm

/-- Reduction after extension of scalars, on a single algebra. -/
@[expose] def extendReductionApp (A : CommAlgCat.{w} R) :
    (extendScalars R S).obj ((reduction I).obj A) ≅
      (reduction J).obj ((extendScalars R S).obj A) :=
  isoMk ((Algebra.TensorProduct.tensorQuotientEquiv (R := R) S A S
    (I.map (algebraMap R A))).trans (Ideal.quotientEquivAlgOfEq S (map_includeRight_eq h A)))

theorem extendReductionApp_tmul (A : CommAlgCat.{w} R) (s : S) (a : A) :
    (extendReductionApp h A).hom.hom (s ⊗ₜ[R] Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (s ⊗ₜ[R] a) := by
  rfl

/-- The ordinary scalar extension and reduction functors commute for an extended ideal. -/
@[expose] def extendReductionIso :
    reduction.{u, w} I ⋙ extendScalars R S ≅ extendScalars R S ⋙ reduction J :=
  NatIso.ofComponents (extendReductionApp h) (by
    intro A B g
    apply ConcreteCategory.hom_ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s a =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap R A)) a
      rfl)

theorem extendReductionIso_tmul (A : CommAlgCat.{w} R) (s : S) (a : A) :
    ((extendReductionIso h).hom.app A).hom (s ⊗ₜ[R] Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (s ⊗ₜ[R] a) := extendReductionApp_tmul h A s a

end CommAlgCat
