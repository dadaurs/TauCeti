/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Connective
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Derived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Derived comparison for nonnegative regular models

On such a model the comparison from derived décalage is induced by the
degreewise scaled inclusions. It becomes an isomorphism under flat change
of scalars inverting the parameter.
-/

public noncomputable section

namespace DerivedCategory

open CategoryTheory Limits CochainComplex

universe u w z

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {C D : CochainComplex (ModuleCat.{u} R) ℤ}
  {f : R} (hf : IsRegular f) (hC : ∀ n, IsSMulRegular (C.X n) f)
  (hc : ∀ i : ℤ, i < 0 → IsZero (C.X i))

/-- Comparison to the input object on a nonnegative regular representative. -/
def principalDecalageComparisonQ :
    (principalDecalage hf).obj (Q.obj C) ⟶ Q.obj C :=
  (principalDecalageQIso hf hC).hom ≫ Q.map (principalDecalageComparison hC hc)

theorem principalDecalageComparisonQ_eq :
    principalDecalageComparisonQ hf hC hc =
      (principalDecalageQIso hf hC).hom ≫ Q.map (principalDecalageComparison hC hc) := by rfl

@[reassoc]
theorem principalDecalageComparisonQ_naturality
    (hD : ∀ n, IsSMulRegular (D.X n) f) (hd : ∀ i : ℤ, i < 0 → IsZero (D.X i)) (φ : C ⟶ D) :
    (principalDecalage hf).map (Q.map φ) ≫ principalDecalageComparisonQ hf hD hd =
      principalDecalageComparisonQ hf hC hc ≫ Q.map φ := by
  rw [principalDecalageComparisonQ, principalDecalageComparisonQ,
    principalDecalageQIso_naturality_assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, principalDecalageComparison_naturality]

variable (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S]
  [HasDerivedCategory.{z} (ModuleCat.{u} S)]

local notation "E" => ModuleCat.extendScalars (algebraMap R S)

theorem isIso_extendScalars_principalDecalageComparisonQ (hs : IsUnit (algebraMap R S f)) :
    IsIso ((E).mapDerivedCategory.map (principalDecalageComparisonQ hf hC hc)) := by
  have : IsIso (((E).mapHomologicalComplex _).map (principalDecalageComparison hC hc)) :=
    isIso_extendScalars_principalDecalageComparison hC hc _ hs
  rw [principalDecalageComparisonQ, Functor.map_comp]
  have h : IsIso ((E).mapDerivedCategory.map (Q.map (principalDecalageComparison hC hc))) := by
    rw [← isIso_comp_right_iff _ ((E).mapDerivedCategoryFactors.hom.app C),
      Functor.mapDerivedCategoryFactors_hom_naturality]
    infer_instance
  infer_instance

end DerivedCategory
