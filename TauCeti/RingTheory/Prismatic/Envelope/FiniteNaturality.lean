/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.FiniteLinearization

/-!
# Naturality of finite-level base change

Linearization after reduction takes semilinear commutative squares to
commutative squares over the reduced target base. The map on the scalar
extensions is the tensor product of the reduced map with the identity.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe u

variable {A B : Type u} [CommRing A] [CommRing B]
  {C : Type*} [Category* C] {W X Z : C ⥤ CommAlgCat.{u} A} {Y T : C ⥤ CommAlgCat.{u} B}
  (n : ℕ) (f : A →+* B)

local notation "M" D:max => Ideal.span {(n : D)}
local notation "q" D:max => Ideal.Quotient.mk (M D)
local notation "F" => Ideal.quotientMap (M B) f Ideal.span_natCast_le_comap
local notation "Q" => quotientNatCast n
local notation "R" => A ⧸ M A
local notation "S" => B ⧸ M B

/-- The action of finite-level scalar extension on maps of diagrams. -/
@[expose] def finiteExtensionMap (u : Z ⟶ X) :
    finiteExtension n f Z ⟶ finiteExtension n f X :=
  letI := (F).toAlgebra
  Functor.whiskerRight (Functor.whiskerRight u (Q)) (extendScalars (R) (S))

theorem finiteExtensionMap_tmul (u : Z ⟶ X) (i : C) (b : B) (z : Z.obj i) :
    letI := (F).toAlgebra
    ((finiteExtensionMap n f u).app i).hom
      ((q B) b ⊗ₜ[R] (show (Q).obj (Z.obj i) from (q (Z.obj i)) z)) =
      (q B) b ⊗ₜ[R] (show (Q).obj (X.obj i) from (q (X.obj i)) ((u.app i).hom z)) := by
  let := (F).toAlgebra
  exact Algebra.TensorProduct.map_tmul (AlgHom.id (S) (S)) ((Q).map (u.app i)).hom _ _

@[simp] theorem finiteExtensionMap_id :
    finiteExtensionMap n f (𝟙 X) = 𝟙 (finiteExtension n f X) := by
  let := (F).toAlgebra
  apply NatTrans.ext
  funext i
  exact ((Q) ⋙ extendScalars (R) (S)).map_id (X.obj i)

theorem finiteExtensionMap_comp (u : W ⟶ Z) (v : Z ⟶ X) :
    finiteExtensionMap n f (u ≫ v) = finiteExtensionMap n f u ≫ finiteExtensionMap n f v := by
  let := (F).toAlgebra
  apply NatTrans.ext
  funext i
  exact ((Q) ⋙ extendScalars (R) (S)).map_comp (u.app i) (v.app i)

variable (a : X ⟶ Y ⋙ restrictScalars f)

theorem finiteLinearization_precomp (u : Z ⟶ X) :
    finiteLinearization n f (u ≫ a) =
      finiteExtensionMap n f u ≫ finiteLinearization n f a := by
  let := (F).toAlgebra
  have e : quotientDiagramOver n f (u ≫ a) =
      Functor.whiskerRight u (Q) ≫ quotientDiagramOver n f a := by
    apply NatTrans.ext
    funext i
    apply quotientNatCast_ext
    intro x
    rfl
  unfold finiteLinearization
  rw [e]
  exact diagramLinearization_precomp (A := R) (B := S) (X := X ⋙ (Q)) (Y := Y ⋙ (Q))
    (quotientDiagramOver n f a) (Functor.whiskerRight u (Q))

theorem finiteLinearization_postcomp (v : Y ⟶ T) :
    finiteLinearization n f (a ≫ Functor.whiskerRight v (restrictScalars f)) =
      finiteLinearization n f a ≫ Functor.whiskerRight v (Q) := by
  let := (F).toAlgebra
  unfold finiteLinearization
  rw [quotientDiagramOver_postcomp]
  exact diagramLinearization_postcomp (A := R) (B := S) (X := X ⋙ (Q)) (Y := Y ⋙ (Q))
    (quotientDiagramOver n f a) (Functor.whiskerRight v (Q))

/-- Naturality in a square whose vertical arrows are semilinear. -/
@[reassoc] theorem finiteLinearization_square (b : Z ⟶ T ⋙ restrictScalars f)
    (u : Z ⟶ X) (v : T ⟶ Y) (h : u ≫ a = b ≫ Functor.whiskerRight v (restrictScalars f)) :
    finiteExtensionMap n f u ≫ finiteLinearization n f a =
      finiteLinearization n f b ≫ Functor.whiskerRight v (Q) := by
  rw [← finiteLinearization_precomp, h, finiteLinearization_postcomp]

end CommAlgCat
