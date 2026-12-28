/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Square
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Polynomial resolutions of arrows of simplicial rings

A simplicial arrow with a fixed coefficient ring `C` is a diagram in the arrow category of
commutative rings over `C`. Resolving each term by the standard polynomial resolution is
functorial with respect to all simplicial operators. The resulting diagram of augmented
simplicial rings has the original target as its augmentation.
-/

public noncomputable section

open CategoryTheory TauCeti
open CategoryTheory.SimplicialObject.Augmented

universe u

namespace Algebra.CotangentComplex.Diagonal

variable {A C : Type u} [CommRing A] [CommRing C]

/-- An arrow `A → B` together with a coefficient map `B → C`. Morphisms are commutative squares
compatible with the coefficient maps. -/
abbrev RingPair (C : Type u) [CommRing C] := Arrow (Over (CommRingCat.of C))

/-- The object of the arrow category given by `A → B → C`. -/
@[expose] def pair {B : Type u} [CommRing B] (f : A →+* B) (π : B →+* C) : RingPair C :=
  Arrow.mk (Over.homMk (U := Over.mk (CommRingCat.ofHom f ≫ CommRingCat.ofHom π))
    (V := Over.mk (CommRingCat.ofHom π)) (CommRingCat.ofHom f) rfl)

variable {X Y Z : RingPair C}

/-- The augmented polynomial resolution of the arrow `A → B`, before passing to coefficients. -/
abbrev polynomial (X : RingPair C) : SimplicialObject.Augmented (CommAlgCat.{u} X.left.left) :=
  letI := X.hom.left.hom.toAlgebra
  (CommAlgCat.polynomialAugmentedResolution.{u, u} X.left.left).obj
    (.of X.left.left X.right.left)

lemma square_comm (f : X ⟶ Y) :
    f.right.left.hom.comp X.hom.left.hom = Y.hom.left.hom.comp f.left.left.hom :=
  congrArg (fun p : X.left ⟶ Y.right ↦ p.left.hom) (Arrow.w f).symm

lemma comm_coeff (f : X ⟶ Y) :
    Y.right.hom.hom.comp f.right.left.hom = X.right.hom.hom :=
  congrArg CommRingCat.Hom.hom (Over.w f.right)

/-- The actual horizontal map of polynomial resolutions of a square over `C`. -/
abbrev polynomialMap (f : X ⟶ Y) :
    (toCommRingCat X.left.left).obj (polynomial X) ⟶
      (toCommRingCat Y.left.left).obj (polynomial Y) :=
  letI := X.hom.left.hom.toAlgebra
  letI := Y.hom.left.hom.toAlgebra
  PolynomialResolution.squareMap (B := .of X.left.left X.right.left)
    (C := .of Y.left.left Y.right.left) f.left.left.hom f.right.left.hom (square_comm f)

lemma isOver_polynomialMap (f : X ⟶ Y) :
    IsOver (polynomialMap f) f.left.left.hom f.right.left.hom := by
  let := X.hom.left.hom.toAlgebra
  let := Y.hom.left.hom.toAlgebra
  exact PolynomialResolution.isOver_squareMap (B := .of X.left.left X.right.left)
    (C := .of Y.left.left Y.right.left) _ _ (square_comm f)

@[simp]
lemma polynomialMap_id (X : RingPair C) : polynomialMap (𝟙 X) = 𝟙 _ := by
  let := X.hom.left.hom.toAlgebra
  exact PolynomialResolution.squareMap_id (B := .of X.left.left X.right.left) (square_comm (𝟙 X))

@[reassoc]
lemma polynomialMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    polynomialMap (f ≫ g) = polynomialMap f ≫ polynomialMap g := by
  let := X.hom.left.hom.toAlgebra
  let := Y.hom.left.hom.toAlgebra
  let := Z.hom.left.hom.toAlgebra
  exact PolynomialResolution.squareMap_comp (B := .of X.left.left X.right.left)
    (C := .of Y.left.left Y.right.left) (D := .of Z.left.left Z.right.left)
    f.left.left.hom f.right.left.hom g.left.left.hom g.right.left.hom
    (square_comm f) (square_comm g) (square_comm (f ≫ g))

/-- Resolve an arrow and forget the algebra structure so that both rings may vary. -/
@[expose] def polynomialFunctor (C : Type u) [CommRing C] :
    RingPair C ⥤ SimplicialObject.Augmented CommRingCat.{u} where
  obj X := (toCommRingCat X.left.left).obj (polynomial X)
  map f := polynomialMap f
  map_id := polynomialMap_id
  map_comp := polynomialMap_comp

/-- Applying the standard resolution levelwise produces a simplicial diagram of augmented
simplicial rings. The outer direction retains the original simplicial operators. -/
@[expose] def polynomialResolution (S : SimplicialObject (RingPair C)) :
    SimplicialObject (SimplicialObject.Augmented CommRingCat.{u}) :=
  S ⋙ polynomialFunctor C

@[simp]
lemma polynomialResolution_map_right (S : SimplicialObject (RingPair C))
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    ((polynomialResolution S).map θ).right = (S.map θ).right.left :=
  CommRingCat.hom_ext (isOver_polynomialMap (S.map θ)).right_hom

/-! ## Input from a morphism of simplicial rings -/

variable {R S R' S' : SimplicialObject CommRingCat.{u}}
  (φ : R ⟶ S) (π : S ⟶ (Functor.const _).obj (CommRingCat.of C))

/-- Bundle an arbitrary morphism of simplicial rings with a compatible augmentation of its
target to `C` as a simplicial arrow over `C`. -/
@[expose] def diagram : SimplicialObject (RingPair C) where
  obj n := pair (φ.app n).hom (π.app n).hom
  map θ := Arrow.homMk
    (Over.homMk (R.map θ) (((φ ≫ π).naturality θ).trans (Category.comp_id _)))
    (Over.homMk (S.map θ) ((π.naturality θ).trans (Category.comp_id _)))
    (Over.OverMorphism.ext (φ.naturality θ))
  map_id n := Arrow.hom_ext _ _ (Over.OverMorphism.ext (R.map_id n))
    (Over.OverMorphism.ext (S.map_id n))
  map_comp θ η := Arrow.hom_ext _ _ (Over.OverMorphism.ext (R.map_comp θ η))
    (Over.OverMorphism.ext (S.map_comp θ η))

/-- A commuting square of simplicial rings compatible with the augmentations gives a map
between their diagrams over `C`. -/
@[expose] def diagramMap (φ' : R' ⟶ S')
    (π' : S' ⟶ (Functor.const _).obj (CommRingCat.of C)) (f : R ⟶ R') (g : S ⟶ S')
    (w : f ≫ φ' = φ ≫ g) (h : g ≫ π' = π) : diagram φ π ⟶ diagram φ' π' where
  app n := Arrow.homMk
    (Over.homMk (f.app n)
      (congr_app (show f ≫ φ' ≫ π' = φ ≫ π by rw [← Category.assoc, w, Category.assoc, h]) n))
    (Over.homMk (g.app n) (congr_app h n)) (Over.OverMorphism.ext (congr_app w n))
  naturality _ _ θ := Arrow.hom_ext _ _ (Over.OverMorphism.ext (f.naturality θ))
    (Over.OverMorphism.ext (g.naturality θ))

/-- Compatible augmentations of the two simplicial rings give a comparison with the constant
arrow. The target augmentation becomes the coefficient map. -/
@[expose] def toConstant (a : A →+* C) (ε : R ⟶ (Functor.const _).obj (CommRingCat.of A))
    (w : ε ≫ (Functor.const _).map (CommRingCat.ofHom a) = φ ≫ π) :
    diagram φ π ⟶ (Functor.const _).obj (pair a (RingHom.id C)) where
  app n := Arrow.homMk
    (Over.homMk (ε.app n) (by
      change ε.app n ≫ CommRingCat.ofHom a ≫ 𝟙 _ = φ.app n ≫ π.app n
      rw [Category.comp_id]
      exact congr_app w n))
    (Over.homMk (π.app n) (Category.comp_id _)) (Over.OverMorphism.ext (congr_app w n))
  naturality _ _ θ := Arrow.hom_ext _ _ (Over.OverMorphism.ext (ε.naturality θ))
    (Over.OverMorphism.ext (π.naturality θ))

variable (P : SimplicialObject.Augmented CommRingCat.{u}) (b : P.right →+* C)

/-- In the transitivity tower `A → B → C`, replacing `B` by an augmented simplicial ring
`P• → B` gives the simplicial arrow `P• → C` with constant target. -/
@[expose] def tower : SimplicialObject (RingPair C) :=
  diagram (P.hom ≫ (Functor.const _).map (CommRingCat.ofHom b)) (𝟙 _)

/-- The map of simplicial arrows `(P• → C) ⟶ (B → C)` induced by the augmentation. -/
@[expose] def towerAugmentation :
    tower P b ⟶ (Functor.const _).obj (pair b (RingHom.id C)) :=
  toConstant _ _ b P.hom (Category.comp_id _).symm

end Algebra.CotangentComplex.Diagonal
