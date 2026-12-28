/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CotangentComplex.DiagonalResolution
public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial
public import Mathlib.RingTheory.Smooth.Basic

/-!
# The diagonal polynomial tower

For an augmented simplicial `A`-algebra `P• → B` and an `A`-algebra map `B → C`, taking the
standard polynomial resolution of `C` over `Pₙ` in every degree produces a bisimplicial ring.
Its diagonal `Q•` carries an `A`-algebra structure, an augmentation to `C` and a map of
simplicial `A`-algebras `P• → Q•` whose composite with the augmentation is the given map
through `B`. Every `Pₙ → Qₙ` is polynomial and hence formally smooth.
-/

public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.SimplicialObject.Augmented

universe u

namespace Algebra.CotangentComplex.Diagonal

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
  (P : SimplicialObject.Augmented (CommAlgCat.{u} A)) (b : P.right →ₐ[A] C)

/-- The resolution of `C` over the individual ring `Pₙ`. -/
abbrev towerRow (n : SimplexCategoryᵒᵖ) :
    SimplicialObject.Augmented (CommAlgCat.{u} (P.left.obj n)) :=
  polynomial ((tower ((toCommRingCat A).obj P) b.toRingHom).obj n)

/-- The diagonal simplicial ring of the polynomial resolutions over the terms of `P`. -/
@[expose] def towerRing : SimplicialObject CommRingCat.{u} :=
  (SimplicialObject.diag _).obj
    (polynomialResolution (tower ((toCommRingCat A).obj P) b.toRingHom) ⋙ drop)

/-- The structure map of the polynomial algebra in degree `n`. -/
abbrev inclusion (n : SimplexCategoryᵒᵖ) : P.left.obj n →+* (towerRing P b).obj n :=
  algebraMap (P.left.obj n) ((towerRow P b n).left.obj n)

/-- The map to `C` in degree `n` is evaluation in the vertical polynomial resolution. -/
abbrev evaluation (n : SimplexCategoryᵒᵖ) : (towerRing P b).obj n →+* C :=
  ((towerRow P b n).augmentation n).toRingHom

lemma map_inclusion {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (t : P.left.obj n) :
    ((towerRing P b).map θ).hom (inclusion P b n t) =
      inclusion P b m ((P.left.map θ).hom t) := by
  let f := (tower ((toCommRingCat A).obj P) b.toRingHom).map θ
  exact (congrArg ((towerRow P b m).left.map θ).hom
    ((isOver_polynomialMap f).left_algebraMap n t)).trans
      (((towerRow P b m).left.map θ).hom.commutes _)

lemma evaluation_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (t : (towerRing P b).obj n) :
    evaluation P b m (((towerRing P b).map θ).hom t) = evaluation P b n t := by
  let f := (tower ((toCommRingCat A).obj P) b.toRingHom).map θ
  exact ((towerRow P b m).augmentation_map θ
    (ringMap (polynomialMap f) n t)).trans ((isOver_polynomialMap f).augmentation n t)

@[simp]
lemma evaluation_inclusion (n : SimplexCategoryᵒᵖ) (t : P.left.obj n) :
    evaluation P b n (inclusion P b n t) = b (P.augmentation n t) :=
  ((towerRow P b n).augmentation n).commutes t

/-- The algebra structure over `A` is induced by that of `Pₙ`. -/
@[expose] def towerTerm (n : SimplexCategoryᵒᵖ) : CommAlgCat.{u} A :=
  letI := ((inclusion P b n).comp (algebraMap A (P.left.obj n))).toAlgebra
  CommAlgCat.of A ((towerRing P b).obj n)

/-- The diagonal polynomial tower as a simplicial `A`-algebra augmented to `C`. -/
@[expose] def towerAlgebra : SimplicialObject.Augmented (CommAlgCat.{u} A) where
  left :=
    { obj := towerTerm P b
      map := fun {n m} θ ↦ CommAlgCat.ofHom (X := towerTerm P b n)
        (Y := towerTerm P b m) { ((towerRing P b).map θ).hom with
          commutes' := fun a ↦ (map_inclusion P b θ (algebraMap A (P.left.obj n) a)).trans
            (congrArg (inclusion P b m) ((P.left.map θ).hom.commutes a)) }
      map_id n := CommAlgCat.hom_ext (AlgHom.ext fun t ↦
        ConcreteCategory.congr_hom ((towerRing P b).map_id n) t)
      map_comp θ η := CommAlgCat.hom_ext (AlgHom.ext fun t ↦
        ConcreteCategory.congr_hom ((towerRing P b).map_comp θ η) t) }
  right := CommAlgCat.of A C
  hom :=
    { app := fun n ↦ CommAlgCat.ofHom (X := towerTerm P b n) (Y := C)
        { evaluation P b n with
          commutes' := fun a ↦ (evaluation_inclusion P b n (algebraMap A (P.left.obj n) a)).trans
            ((congrArg b ((P.augmentation n).commutes a)).trans (b.commutes a)) }
      naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext (evaluation_map P b θ)) }

/-- The natural inclusion `P• → Q•` of simplicial `A`-algebras. -/
@[expose] def towerInclusion : P.left ⟶ (towerAlgebra P b).left where
  app n := CommAlgCat.ofHom (X := P.left.obj n) (Y := towerTerm P b n)
    { inclusion P b n with commutes' := fun _ ↦ rfl }
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun t ↦ (map_inclusion P b θ t).symm)

@[reassoc]
lemma towerInclusion_augmentation :
    towerInclusion P b ≫ (towerAlgebra P b).hom =
      P.hom ≫ (Functor.const _).map (CommAlgCat.ofHom b) := by
  ext n t
  exact evaluation_inclusion P b n t

/-- The upper maps are formally smooth, since the `n`-th term is polynomial over `Pₙ`. -/
lemma formallySmooth_towerInclusion (n : SimplexCategoryᵒᵖ) :
    letI := ((towerInclusion P b).app n).hom.toRingHom.toAlgebra
    Algebra.FormallySmooth (P.left.obj n) ((towerAlgebra P b).left.obj n) := by
  change @Algebra.FormallySmooth (P.left.obj n) ((towerRow P b n).left.obj n) _ _
    (algebraMap _ _).toAlgebra
  rw [toAlgebra_algebraMap]
  exact Algebra.instFormallySmoothMvPolynomial (R := P.left.obj n) _

end Algebra.CotangentComplex.Diagonal
