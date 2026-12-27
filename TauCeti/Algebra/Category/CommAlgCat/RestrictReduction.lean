/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Reduction and restriction of scalars for commutative algebras

A homomorphism of pairs `(R,I) → (S,J)` induces a comparison from reduction
modulo `I` of a restricted algebra to restriction of its reduction modulo `J`.
It is an isomorphism whenever `IS = J`, without any flatness assumption.
-/

public noncomputable section

open CategoryTheory

namespace CommAlgCat

universe v

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
  {I : Ideal R} {J : Ideal S} (h : I.map φ ≤ J)


theorem map_restrictScalars (A : CommAlgCat.{v} S) :
    I.map (algebraMap R ((restrictScalars.{v} φ).obj A)) = (I.map φ).map (algebraMap S A) :=
  (Ideal.map_map φ (algebraMap S A)).symm

/-- The comparison on a single algebra over the larger base. -/
@[expose] def restrictReductionApp (h : I.map φ ≤ J) (A : CommAlgCat.{v} S) :
    (reduction I).obj ((restrictScalars.{v} φ).obj A) ⟶
      (restrictScalars.{v} φ).obj ((reduction J).obj A) :=
  quotientLift (I := I.map (algebraMap R ((restrictScalars.{v} φ).obj A)))
    ((restrictScalars.{v} φ).map ((toReduction J).app A)) fun x hx ↦ by
    rw [map_restrictScalars] at hx
    rw [toReduction_app]
    change (quotientMk (J.map (algebraMap S A))).hom x = 0
    rw [quotientMk_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.map_mono h hx)

theorem restrictReductionApp_mk (A : CommAlgCat.{v} S) (x : A) :
    (restrictReductionApp φ h A).hom (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := by
  erw [restrictReductionApp, quotientLift_apply, toReduction_app]
  exact quotientMk_apply _ _

/-- Reduction of a restricted algebra maps naturally to the restricted reduction. -/
@[expose] def restrictReduction (h : I.map φ ≤ J) :
    (restrictScalars.{v} φ) ⋙ reduction I ⟶ reduction J ⋙ (restrictScalars.{v} φ) where
  app := restrictReductionApp φ h
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective
      (I := I.map (algebraMap R ((restrictScalars.{v} φ).obj A))) x
    change (restrictReductionApp φ h B).hom
        (((reduction I).map ((restrictScalars.{v} φ).map f)).hom _) =
      ((reduction J).map f).hom ((restrictReductionApp φ h A).hom _)
    rw [reduction_map_hom_mk, restrictReductionApp_mk, restrictReductionApp_mk,
      reduction_map_hom_mk]
    rfl

theorem toReduction_restrictReduction (A : CommAlgCat.{v} S) :
    (toReduction I).app ((restrictScalars.{v} φ).obj A) ≫ (restrictReduction φ h).app A =
      (restrictScalars.{v} φ).map ((toReduction J).app A) := by
  rw [toReduction_app]
  exact quotientMk_comp_quotientLift _ _

/-- If the second ideal is extended from the first, the comparison is bijective. -/
theorem restrictReductionApp_bijective (he : I.map φ = J) (A : CommAlgCat.{v} S) :
    Function.Bijective (restrictReductionApp φ he.le A).hom := by
  have e : I.map (algebraMap R ((restrictScalars.{v} φ).obj A)) = J.map (algebraMap S A) := by
    rw [map_restrictScalars, he]
  have hh : ⇑(restrictReductionApp φ he.le A).hom = ⇑(Ideal.quotEquivOfEq e) := by
    funext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact restrictReductionApp_mk _ _ _ _
  rw [hh]
  exact (Ideal.quotEquivOfEq e).bijective

private theorem isIso_bijective {A B : CommAlgCat.{v} R} (g : A ⟶ B)
    (hg : Function.Bijective g.hom) : IsIso g :=
  (isoMk (AlgEquiv.ofBijective g.hom hg)).isIso_hom

/-- Reduction commutes with restriction of scalars for an extended ideal. -/
def restrictReductionIso (he : I.map φ = J) :
    (restrictScalars.{v} φ) ⋙ reduction I ≅ reduction J ⋙ (restrictScalars.{v} φ) :=
  NatIso.ofComponents (fun A ↦ by
    have : IsIso (restrictReductionApp φ he.le A) :=
      isIso_bijective _ (restrictReductionApp_bijective φ he A)
    exact asIso (restrictReductionApp φ he.le A)) (fun f ↦ (restrictReduction φ he.le).naturality f)

theorem restrictReductionIso_hom (he : I.map φ = J) :
    (restrictReductionIso.{v} φ he).hom = restrictReduction φ he.le := by
  apply NatTrans.ext
  rfl

end CommAlgCat
