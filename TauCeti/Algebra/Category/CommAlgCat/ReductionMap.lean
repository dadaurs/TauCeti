/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Quotient

/-!
# Transition maps for reductions of commutative algebras

An inclusion of ideals of the scalar ring induces a natural map
between the two reduction functors. This constructs change of modulus
for arbitrary diagrams, allowing different generators of a principal
ideal without transports of the resulting quotient algebras.
-/

public noncomputable section

open CategoryTheory

universe u v

namespace CommAlgCat

variable {R : Type u} [CommRing R] {I J K : Ideal R}

/-- The transition map on reduction for an inclusion of base ideals. -/
@[expose] def reductionMap (h : I ≤ J) : reduction.{u, v} I ⟶ reduction J where
  app A := ofHom (Ideal.Quotient.liftₐ (I.map (algebraMap R A))
    (Ideal.Quotient.mkₐ R (J.map (algebraMap R A))) (fun _ ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.map_mono h ha)))
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap R A)) x
    rfl

theorem reductionMap_app_mk (h : I ≤ J) (A : CommAlgCat.{v} R) (a : A) :
    ((reductionMap h).app A).hom (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl

@[reassoc (attr := simp)]
theorem toReduction_reductionMap (h : I ≤ J) :
    toReduction.{u, v} I ≫ reductionMap h = toReduction J := by
  ext1
  funext A
  apply ConcreteCategory.hom_ext
  intro x
  change ((reductionMap h).app A).hom (((toReduction I).app A).hom x) =
    ((toReduction J).app A).hom x
  erw [toReduction_app, quotientMk_apply, reductionMap_app_mk, toReduction_app, quotientMk_apply]

@[simp] theorem reductionMap_refl (I : Ideal R) :
    reductionMap.{u, v} (le_refl I) = 𝟙 (reduction I) := by
  ext1
  funext A
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap R A)) x
  rfl

@[reassoc (attr := simp)]
theorem reductionMap_comp (h : I ≤ J) (k : J ≤ K) :
    reductionMap.{u, v} h ≫ reductionMap k = reductionMap (h.trans k) := by
  ext1
  funext A
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap R A)) x
  rfl

/-- Canonical comparison of quotient functors for equal ideals. -/
@[expose] def reductionIso (h : I = J) : reduction.{u, v} I ≅ reduction J where
  hom := reductionMap h.le
  inv := reductionMap h.ge
  hom_inv_id := (reductionMap_comp _ _).trans (reductionMap_refl I)
  inv_hom_id := (reductionMap_comp _ _).trans (reductionMap_refl J)

variable {C : Type*} [Category* C] {X Y Z : C ⥤ CommAlgCat.{v} R}

/-- Reduce a morphism of diagrams while changing the base ideal. -/
@[expose] def reduceAlong (a : X ⟶ Y) (h : I ≤ J) : X ⋙ reduction I ⟶ Y ⋙ reduction J :=
  Functor.whiskerRight a (reduction I) ≫ Functor.whiskerLeft Y (reductionMap h)

theorem reduceAlong_app_mk (a : X ⟶ Y) (h : I ≤ J) (i : C) (x : X.obj i) :
    ((reduceAlong a h).app i).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ((a.app i).hom x) := rfl

@[reassoc] theorem toReduction_reduceAlong (a : X ⟶ Y) (h : I ≤ J) :
    Functor.whiskerLeft X (toReduction I) ≫ reduceAlong a h =
      a ≫ Functor.whiskerLeft Y (toReduction J) := by
  ext1
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  change ((reduceAlong a h).app i).hom (((toReduction I).app (X.obj i)).hom x) =
    ((toReduction J).app (Y.obj i)).hom ((a.app i).hom x)
  erw [toReduction_app, quotientMk_apply, reduceAlong_app_mk, toReduction_app, quotientMk_apply]

@[reassoc] theorem reduceAlong_comp (a : X ⟶ Y) (b : Y ⟶ Z) (h : I ≤ J) (k : J ≤ K) :
    reduceAlong a h ≫ reduceAlong b k = reduceAlong (a ≫ b) (h.trans k) := by
  ext1
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (algebraMap R (X.obj i))) x
  rfl

@[simp] theorem reduceAlong_refl (a : X ⟶ Y) (I : Ideal R) :
    reduceAlong a (le_refl I) = Functor.whiskerRight a (reduction I) := by
  simp [reduceAlong]

end CommAlgCat
