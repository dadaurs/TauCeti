/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Reduction of commutative algebras as a change of base

Reduction modulo an ideal is naturally isomorphic to scalar extension to
the quotient ring followed by restriction of scalars. The component sends
the class of an element to its image under the base change map.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] (I : Ideal R)

local notation "E" => extendScalars R (R ⧸ I) ⋙ restrictScalars (Ideal.Quotient.mk I)

/-- The quotient algebra identified with the restriction of its base change. -/
@[expose] def reductionBaseChangeApp (B : CommAlgCat.{max v u} R) :
    (reduction I).obj B ≅ (E).obj B :=
  isoMk ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).restrictScalars R)

theorem reductionBaseChangeApp_mk (B : CommAlgCat.{max v u} R) (b : B) :
    (reductionBaseChangeApp I B).hom.hom (Ideal.Quotient.mk _ b) =
      (1 : R ⧸ I) ⊗ₜ[R] b := by
  exact Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk B I b

/-- Reduction is extension along the quotient map followed by restriction. -/
@[expose] def reductionBaseChangeIso :
    reduction.{u, max v u} I ≅ (E) :=
  NatIso.ofComponents (reductionBaseChangeApp I) (by
    intro B C f
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective
      (I := I.map (algebraMap R B)) x
    rfl)

theorem reductionBaseChangeIso_mk (B : CommAlgCat.{max v u} R) (b : B) :
    ((reductionBaseChangeIso I).hom.app B).hom (Ideal.Quotient.mk _ b) =
      (1 : R ⧸ I) ⊗ₜ[R] b :=
  reductionBaseChangeApp_mk I B b

end CommAlgCat
