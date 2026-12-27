/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion
public import TauCeti.RingTheory.DeltaRing.PadicIntMap

/-!
# Canonical p-adic coefficients on a complete ring

Construct the structure map by applying adic completion to the integer
cast. Its uniqueness gives naturality, delta compatibility and linearity
of ring maps. The algebra structure is supplied as a definition so that
callers can keep any existing structure.
-/

public noncomputable section

namespace TauCeti.DeltaRing

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

local notation "M" R:max => Ideal.span {(p : R)}

section

variable [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- The canonical ring map from the p-adic integers, via completion of the
integer cast. -/
def padicIntMap : ℤ_[p] →+* A :=
  let u := AdicCompletion.mapₐ (Algebra.ofId ℤ A)
    (I := M ℤ) (I' := M A) Ideal.span_natCast_le_comap
  (AdicCompletion.ofAlgEquiv (M A)).symm.toRingEquiv.toRingHom.comp
    (u.toRingHom.comp (PadicInt.adicCompletionRingEquiv p).toRingHom)

/-- A choice of coefficients when no structure has been specified. -/
@[expose, instance_reducible] def padicIntAlgebra : Algebra ℤ_[p] A := (padicIntMap p A).toAlgebra

theorem padicIntMap_eq [Algebra ℤ_[p] A] : padicIntMap p A = algebraMap ℤ_[p] A :=
  padicInt_ringHom_ext _ _

theorem isDeltaMap_padicIntMap [DeltaRing p A] : IsDeltaMap p (padicIntMap p A) :=
  isDeltaMap_padicInt _

variable {A} {B : Type*} [CommRing B] [IsAdicComplete (Ideal.span {(p : B)}) B]

theorem comp_padicIntMap (f : A →+* B) :
    f.comp (padicIntMap p A) = padicIntMap p B :=
  padicInt_ringHom_ext _ _

end

variable {A} {B C : Type*} [CommRing B] [CommRing C]
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] [Algebra ℤ_[p] C]
  [IsHausdorff (Ideal.span {(p : B)}) B] [IsHausdorff (Ideal.span {(p : C)}) C]

/-- A homomorphism with separated target is automatically linear over
the given p-adic coefficient rings. -/
@[expose] def toPadicAlgHom (f : A →+* B) : A →ₐ[ℤ_[p]] B where
  __ := f
  commutes' x := DFunLike.congr_fun
    (padicInt_ringHom_ext (f.comp (algebraMap ℤ_[p] A)) (algebraMap ℤ_[p] B)) x

@[simp] theorem toPadicAlgHom_apply (f : A →+* B) (x : A) :
    toPadicAlgHom p f x = f x := rfl

theorem toPadicAlgHom_comp (f : A →+* B) (g : B →+* C) :
    toPadicAlgHom p (g.comp f) = (toPadicAlgHom p g).comp (toPadicAlgHom p f) := rfl

theorem padicInt_isScalarTower [Algebra A B] : IsScalarTower ℤ_[p] A B :=
  IsScalarTower.of_algebraMap_eq' (padicInt_ringHom_ext _ _)

end TauCeti.DeltaRing
