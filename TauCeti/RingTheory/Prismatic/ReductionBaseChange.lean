/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange.ReductionAdjoint
public import TauCeti.Algebra.Category.CommAlgCat.ReductionComposition

/-!
# Ordinary change of base of thickened Hodge–Tate diagrams

Prism rigidity applies the extension and restriction isomorphisms to
every power of the prism ideal. In particular the reduction of an ordinary
base change diagram is again a base change diagram. No boundedness,
orientation or flatness is required for these statements.
-/

public noncomputable section

open CategoryTheory CommAlgCat
open scoped TensorProduct

namespace TauCeti.Prism.Hom

universe u v w

variable {p : ℕ} [Fact p.Prime] {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B} (f : Hom P Q) (n : ℕ)

theorem map_ideal_pow : (P.ideal ^ n).map f.toRingHom = Q.ideal ^ n := by
  rw [Ideal.map_pow, f.map_ideal_eq]

/-- Restricting a thickening is thickening the restricted algebra. -/
@[expose] def restrictThickening :
    restrictScalars.{w} f.toRingHom ⋙ reduction (P.ideal ^ n) ≅
      reduction (Q.ideal ^ n) ⋙ restrictScalars f.toRingHom :=
  restrictReductionIso f.toRingHom (f.map_ideal_pow n)

/-- Extending a thickening is thickening the extended algebra. -/
@[expose] def extendThickening :
    letI := f.toRingHom.toAlgebra
    reduction.{u, w} (P.ideal ^ n) ⋙ extendScalars A B ≅
      extendScalars A B ⋙ reduction (Q.ideal ^ n) :=
  letI := f.toRingHom.toAlgebra
  extendReductionIso (S := B) (f.map_ideal_pow n)

theorem extendThickening_tmul (X : CommAlgCat.{w} A) (b : B) (x : X) :
    letI := f.toRingHom.toAlgebra
    ((f.extendThickening n).hom.app X).hom (b ⊗ₜ[A] Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (b ⊗ₜ[A] x) := by
  let := f.toRingHom.toAlgebra
  exact extendReductionIso_tmul (f.map_ideal_pow n) X b x

variable {C : Type*} [Category* C]
  {X : C ⥤ CommAlgCat.{max v w} A} {Y : C ⥤ CommAlgCat.{max v w} B}
  (a : X ⟶ Y ⋙ restrictScalars f.toRingHom) (i : C)

/-- Pull back a diagram morphism to the thickening of order `n`. -/
@[expose] def thickenMap :
    X ⋙ reduction (P.ideal ^ n) ⟶ (Y ⋙ reduction (Q.ideal ^ n)) ⋙ restrictScalars f.toRingHom :=
  reductionAlong f.toRingHom a (f.map_ideal_pow n).le

theorem thickenMap_mk (x : X.obj i) :
    ((f.thickenMap n a).app i).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ((a.app i).hom x) :=
  reductionAlong_mk f.toRingHom a (f.map_ideal_pow n).le i x

/-- A diagram obtained by ordinary scalar extension remains so at every order. -/
theorem thickenMap_isIso :
    letI := f.toRingHom.toAlgebra
    IsIso ((extendScalarsHomEquiv A B _ _).symm (a.app i)) →
      IsIso ((extendScalarsHomEquiv A B _ _).symm ((f.thickenMap n a).app i)) := by
  let := f.toRingHom.toAlgebra
  intro ha
  exact isIso_reductionAlong_of_isIso (f.map_ideal_pow n) a i

end TauCeti.Prism.Hom
