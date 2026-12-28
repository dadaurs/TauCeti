/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.AdicLogNaturalityTransition
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedConnective

/-!
# Derived comparison for semilinear maps of regular models

Restrict scalars along a coefficient homomorphism and pass to the derived
category. This construction carries a square of chain maps to the derived
square. Applied to décalage, it respects comparison on nonnegative models.
-/

public noncomputable section

namespace DerivedCategory

open CategoryTheory Limits CochainComplex

universe u w z

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{z} (ModuleCat.{u} S)]
  {C C' : CochainComplex (ModuleCat.{u} R) ℤ} {D D' : CochainComplex (ModuleCat.{u} S) ℤ}

local notation "F" => ModuleCat.restrictScalars σ
local notation "res" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)

variable (φ : C ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex _).obj D)

/-- The derived semilinear map on given representatives. -/
def semilinearMapQ : Q.obj C ⟶ (F).mapDerivedCategory.obj (Q.obj D) :=
  Q.map φ ≫ (F).mapDerivedCategoryFactors.inv.app D

theorem semilinearMapQ_eq :
    semilinearMapQ σ φ = Q.map φ ≫ (F).mapDerivedCategoryFactors.inv.app D := by rfl

@[reassoc]
theorem semilinearMapQ_naturality (ψ : C' ⟶ (res).obj D') (a : C ⟶ C') (b : D ⟶ D')
    (h : a ≫ ψ = φ ≫ (res).map b) :
    Q.map a ≫ semilinearMapQ σ ψ =
      semilinearMapQ σ φ ≫ (F).mapDerivedCategory.map (Q.map b) := by
  have e : Q.map ((res).map b) ≫ (F).mapDerivedCategoryFactors.inv.app D' =
      (F).mapDerivedCategoryFactors.inv.app D ≫ (F).mapDerivedCategory.map (Q.map b) :=
    (F).mapDerivedCategoryFactors.inv.naturality b
  rw [semilinearMapQ, semilinearMapQ, ← Category.assoc, ← Functor.map_comp, h,
    Functor.map_comp, Category.assoc, e, Category.assoc]

theorem isIso_semilinearMapQ [QuasiIso φ] : IsIso (semilinearMapQ σ φ) := by
  have : IsIso (Q.map φ) := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  unfold semilinearMapQ
  infer_instance

variable {a : R} {b : S} (ha : IsRegular a) (hb : IsRegular b)
  (hC : ∀ n, IsSMulRegular (C.X n) a) (hD : ∀ n, IsSMulRegular (D.X n) b) (e : σ a = b)

/-- The semilinear map of derived décalages represented by the divided cochain map. -/
def principalDecalageSemilinearMapQ :
    (principalDecalage ha).obj (Q.obj C) ⟶
      (F).mapDerivedCategory.obj ((principalDecalage hb).obj (Q.obj D)) :=
  (principalDecalageQIso ha hC).hom ≫
    semilinearMapQ σ (principalDecalageSemilinearMap σ hC hD e φ) ≫
    (F).mapDerivedCategory.map (principalDecalageQIso hb hD).inv

@[reassoc]
theorem principalDecalageQIso_inv_semilinearMapQ :
    (principalDecalageQIso ha hC).inv ≫ principalDecalageSemilinearMapQ σ φ ha hb hC hD e =
      semilinearMapQ σ (principalDecalageSemilinearMap σ hC hD e φ) ≫
        (F).mapDerivedCategory.map (principalDecalageQIso hb hD).inv := by
  rw [principalDecalageSemilinearMapQ, Iso.inv_hom_id_assoc]

@[reassoc]
theorem principalDecalageSemilinearMapQ_comparison
    (hc : ∀ i : ℤ, i < 0 → IsZero (C.X i)) (hd : ∀ i : ℤ, i < 0 → IsZero (D.X i)) :
    principalDecalageSemilinearMapQ σ φ ha hb hC hD e ≫
      (F).mapDerivedCategory.map (principalDecalageComparisonQ hb hD hd) =
    principalDecalageComparisonQ ha hC hc ≫ semilinearMapQ σ φ := by
  rw [principalDecalageSemilinearMapQ, principalDecalageComparisonQ_eq,
    principalDecalageComparisonQ_eq, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_assoc, Category.assoc,
    semilinearMapQ_naturality σ _ φ _ _
      (principalDecalageSemilinearMap_comparison σ e hC hD φ hc hd).symm]

theorem isIso_principalDecalageSemilinearMapQ [QuasiIso φ] :
    IsIso (principalDecalageSemilinearMapQ σ φ ha hb hC hD e) := by
  have := quasiIso_principalDecalageSemilinearMap σ e hC hD φ
  have := isIso_semilinearMapQ σ (principalDecalageSemilinearMap σ hC hD e φ)
  unfold principalDecalageSemilinearMapQ
  infer_instance

end DerivedCategory
