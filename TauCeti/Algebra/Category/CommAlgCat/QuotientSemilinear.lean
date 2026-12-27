/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.QuotientNatCast

/-!
# Reduction of semilinear maps

Reducing a semilinear map of algebras modulo a natural number gives a
semilinear map over the reduced base map. We retain the given base ring
homomorphism as a parameter, so this also applies to endomorphisms
giving nonstandard module structures.
-/

public noncomputable section

open CategoryTheory

namespace CommAlgCat

universe u v w

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] (n : ℕ) (f : A →+* B)

local notation "M" T:max => Ideal.span {(n : T)}
local notation "q" T:max => Ideal.Quotient.mk (M T)
local notation "Q" => quotientNatCast n
local notation "F" => Ideal.quotientMap (M B) f Ideal.span_natCast_le_comap

/-- Reduction of a morphism over the given change of scalars. -/
@[expose] def quotientOver {R : CommAlgCat.{w} A} {S : CommAlgCat.{w} B}
    (a : R ⟶ (restrictScalars f).obj S) :
    (Q).obj R ⟶ (restrictScalars (F)).obj ((Q).obj S) := by
  refine ConcreteCategory.ofHom (C := CommAlgCat (A ⧸ M A)) (X := (Q).obj R)
    (Y := (restrictScalars (F)).obj ((Q).obj S)) {
    toRingHom := Ideal.quotientMap (M S) a.hom.toRingHom Ideal.span_natCast_le_comap
    commutes' := ?_ }
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (q S) (a.hom.commutes x)

theorem quotientOver_mk {R : CommAlgCat.{w} A} {S : CommAlgCat.{w} B}
    (a : R ⟶ (restrictScalars f).obj S) (x : R) :
    (quotientOver n f a).hom ((q R) x) = (q S) (a.hom x) := rfl

variable {C : Type*} [Category* C] {X : C ⥤ CommAlgCat.{w} A}
  {Y : C ⥤ CommAlgCat.{w} B} (a : X ⟶ Y ⋙ restrictScalars f)

/-- Semilinear reduction on diagrams. -/
@[expose, simps] def quotientDiagramOver :
    X ⋙ (Q) ⟶ (Y ⋙ (Q)) ⋙ restrictScalars (F) where
  app i := quotientOver n f (a.app i)
  naturality i j g := by
    apply quotientNatCast_ext
    intro x
    exact congrArg (q (Y.obj j)) (ConcreteCategory.congr_hom (a.naturality g) x)

theorem quotientDiagramOver_app_mk (i : C) (x : X.obj i) :
    ((quotientDiagramOver n f a).app i).hom ((q (X.obj i)) x) =
      (q (Y.obj i)) ((a.app i).hom x) := rfl

/-- Reducing a semilinear map commutes with postcomposition. -/
theorem quotientDiagramOver_postcomp {T : C ⥤ CommAlgCat.{w} B} (b : Y ⟶ T) :
    quotientDiagramOver n f (a ≫ Functor.whiskerRight b (restrictScalars f)) =
      quotientDiagramOver n f a ≫
        Functor.whiskerRight (Functor.whiskerRight b (Q)) (restrictScalars (F)) := by
  apply NatTrans.ext
  funext i
  apply quotientNatCast_ext
  intro x
  rfl

end CommAlgCat
