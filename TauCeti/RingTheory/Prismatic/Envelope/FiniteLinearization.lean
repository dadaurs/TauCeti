/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.LinearizationIso
public import TauCeti.Algebra.Category.CommAlgCat.QuotientSemilinear

/-!
# Linearizing semilinear maps at finite level

For a map over a base homomorphism, form the ordinary base change of
the reduced diagram along the reduced homomorphism. The resulting map
is an isomorphism for a pushout modulo the chosen integer, even when
the original square before reduction is not a pushout.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe u

variable {A B : Type u} [CommRing A] [CommRing B]
  {C : Type*} [Category* C] {X : C ⥤ CommAlgCat.{u} A} {Y : C ⥤ CommAlgCat.{u} B}
  (n : ℕ) (f : A →+* B) (a : X ⟶ Y ⋙ restrictScalars f)

local notation "M" T:max => Ideal.span {(n : T)}
local notation "q" T:max => Ideal.Quotient.mk (M T)
local notation "F" T:max g:max => Ideal.quotientMap (M T) g Ideal.span_natCast_le_comap
local notation "Q" => quotientNatCast n
local notation "R" => A ⧸ M A
local notation "S" => B ⧸ M B

/-- Tensoring the reduced terms over the reduced base, with the scalar
action determined by the given map. -/
@[expose] def finiteExtension (X : C ⥤ CommAlgCat.{u} A) :
    C ⥤ CommAlgCat.{u} (S) :=
  letI := (F B f).toAlgebra
  (X ⋙ (Q)) ⋙ extendScalars (R) (S)

/-- Linearize a semilinear map on the reduced diagram. -/
@[expose] def finiteLinearization : finiteExtension n f X ⟶ Y ⋙ (Q) :=
  letI := (F B f).toAlgebra
  diagramLinearization (A := R) (B := S) (X := X ⋙ (Q)) (Y := Y ⋙ (Q))
    (quotientDiagramOver n f a)

theorem finiteLinearization_tmul (i : C) (b : B) (x : X.obj i) :
    letI := (F B f).toAlgebra
    ((finiteLinearization n f a).app i).hom
        ((q B) b ⊗ₜ[R] (show (Q).obj (X.obj i) from (q (X.obj i)) x)) =
      (q (Y.obj i)) (algebraMap B (Y.obj i) b * (show Y.obj i from (a.app i).hom x)) := by
  let := (F B f).toAlgebra
  refine (diagramLinearization_tmul (A := R) (B := S) (X := X ⋙ (Q)) (Y := Y ⋙ (Q))
    (quotientDiagramOver n f a) i ((q B) b) ((q (X.obj i)) x)).trans ?_
  rw [Algebra.smul_def]
  exact (map_mul (q (Y.obj i)) _ _).symm

/-- Pushout squares on finite quotients give a natural scalar-extension isomorphism. -/
theorem isIso_finiteLinearization
    (h : ∀ i, IsPushout (CommRingCat.ofHom (F B f))
      (CommRingCat.ofHom (F(X.obj i)(algebraMap A (X.obj i))))
      (CommRingCat.ofHom (F(Y.obj i)(algebraMap B (Y.obj i))))
      (CommRingCat.ofHom (F(Y.obj i)(a.app i).hom.toRingHom))) :
    IsIso (finiteLinearization n f a) := by
  let := (F B f).toAlgebra
  exact isIso_diagramLinearization (A := R) (B := S) (X := X ⋙ (Q)) (Y := Y ⋙ (Q))
    (quotientDiagramOver n f a) h

end CommAlgCat
