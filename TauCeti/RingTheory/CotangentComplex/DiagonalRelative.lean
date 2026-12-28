/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CotangentComplex.Diagonal
public import TauCeti.RingTheory.CotangentComplex.DiagonalTower
public import TauCeti.RingTheory.CotangentComplex.SimplicialTower

/-!
# Relative differentials of the diagonal polynomial tower

For `P• → B` and `B → C`, let `Q•` be the diagonal of the resolutions of `C` over `Pₙ`.
The relative differential complex of `P• → Q•` agrees with the diagonal cotangent complex
of the simplicial arrow `P• → C`. This identifies the right-hand complex in the short exact
sequence of the polynomial tower, before passing to the derived category.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology ComplexShape TauCeti
open CategoryTheory.SimplicialObject.Augmented

universe u

namespace Algebra.CotangentComplex.Diagonal

variable {A C : Type u} [CommRing A] [CommRing C]

section AlgebraMap

variable {S T : Type u} [CommRing S] [CommRing T] (π : T →+* C) {a a' : Algebra S T}

private def transport (h : a = a') :
    @tensorDifferentials S _ T C _ a _ π ≅ @tensorDifferentials S _ T C _ a' _ π :=
  eqToIso (congrArg (fun u ↦ @tensorDifferentials S _ T C _ u _ π) h)

private lemma transport_D (h : a = a') (t : T) :
    (transport π h).hom.hom (@tensorDifferentials.D S _ T C _ a _ π t) =
      @tensorDifferentials.D S _ T C _ a' _ π t := by
  subst h
  rfl

end AlgebraMap

variable [Algebra A C] (P : SimplicialObject.Augmented (CommAlgCat.{u} A)) (b : P.right →ₐ[A] C)

/-- The diagonal term `C ⊗[Qₙ] Ω[Qₙ⁄Pₙ]` agrees with the degree `n` term of the cotangent
model of `Pₙ → C` after the identity scalar extension. -/
def relativeTermIso (n : SimplexCategoryᵒᵖ) :
    (differentialTower.relativeDifferentials (towerAlgebra P b) (towerInclusion P b)).obj n ≅
      (row (towerRow P b n) (RingHom.id C)).obj n :=
  transport (evaluation P b n)
    (@toAlgebra_algebraMap (P.left.obj n) ((towerRow P b n).left.obj n) _ _ _) ≪≫
    (differentials.objIso (towerRow P b n) n).symm ≪≫
    ((rowIdIso (towerRow P b n)).app n).symm

@[simp]
lemma relativeTermIso_hom_D (n : SimplexCategoryᵒᵖ) (t : (towerAlgebra P b).left.obj n) :
    (relativeTermIso P b n).hom.hom
        (differentialTower.D (towerAlgebra P b) (towerInclusion P b) n t) =
      D (towerRow P b n) (RingHom.id C) n t := by
  let e := @toAlgebra_algebraMap (P.left.obj n) ((towerRow P b n).left.obj n) _ _ _
  have h := (congrArg (transport (evaluation P b n) e).hom.hom
    (differentialTower.D_eq_tensorDifferentials_D (towerAlgebra P b)
      (towerInclusion P b) n t)).trans (transport_D _ e t)
  exact (congrArg ((rowIdIso (towerRow P b n)).inv.app n).hom
    ((congrArg (differentials.objIso (towerRow P b n) n).inv.hom h).trans
      (differentials.objIso_inv_D _ _ _))).trans (rowIdIso_inv_D _ _)

/-- The relative differentials in the transitivity sequence form precisely the simplicial
diagonal of the standard cotangent models of `Pₙ → C`. -/
@[expose] def relativeIso :
    differentialTower.relativeDifferentials (towerAlgebra P b) (towerInclusion P b) ≅
      (diagonal C).obj (tower ((toCommRingCat A).obj P) b.toRingHom) :=
  NatIso.ofComponents (relativeTermIso P b) fun {n m} θ ↦ by
    apply differentialTower.relativeDifferentials_hom_ext
    intro t
    let S := tower ((toCommRingCat A).obj P) b.toRingHom
    exact ((congrArg (relativeTermIso P b m).hom.hom
      (differentialTower.relativeDifferentials_map_D (towerAlgebra P b)
        (towerInclusion P b) θ t)).trans (relativeTermIso_hom_D P b m _)).trans
      ((congrArg (((diagonal C).obj S).map θ).hom (relativeTermIso_hom_D P b n t)).trans
        (diagonal_map_D S θ t)).symm

/-- The right-hand complex in the transitivity sequence of the diagonal tower is the
diagonal cotangent complex, with its full cohomological grading. -/
@[expose] def relativeComplexIso :
    differentialTower.relativeComplex (towerAlgebra P b) (towerInclusion P b) ≅
      (complex C).obj (tower ((toCommRingCat A).obj P) b.toRingHom) :=
  (alternatingFaceMapComplex _ ⋙ embeddingDownNat.extendFunctor _).mapIso (relativeIso P b)

/-- The middle complex of the transitivity sequence has the expected degree-zero homology. -/
instance quasiIsoAt_towerAlgebra_toKaehler :
    QuasiIsoAt (towerAlgebra P b).toKaehler 0 :=
  (towerAlgebra P b).quasiIsoAt_toKaehler (towerAlgebra_surjective P b)
    (towerAlgebra_exists_face P b)

section Comparison

variable [Algebra P.right C] [IsScalarTower A P.right C]

/-- The canonical right comparison sends the diagonal cotangent model of `P• → C` to the
ordinary cotangent model of `P.right → C` via the augmentation of `P`. -/
@[expose] def rightComparison :
    (complex C).obj (tower ((toCommRingCat A).obj P) (algebraMap P.right C)) ⟶
      model P.right C :=
  comparison P.right C
    (towerAugmentation ((toCommRingCat A).obj P) (algebraMap P.right C))

/-- Via the identification with relative differentials, the right comparison is a chain map
from the third term of the short exact sequence to the ordinary cotangent model. -/
@[expose] def relativeComparison :
    differentialTower.relativeComplex
        (towerAlgebra P (IsScalarTower.toAlgHom A P.right C))
        (towerInclusion P (IsScalarTower.toAlgHom A P.right C)) ⟶
      model P.right C :=
  (relativeComplexIso P (IsScalarTower.toAlgHom A P.right C)).hom ≫ rightComparison P

end Comparison

end Algebra.CotangentComplex.Diagonal
