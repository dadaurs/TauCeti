/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CotangentComplex.Basic
public import TauCeti.RingTheory.CotangentComplex.DiagonalRelative
public import TauCeti.RingTheory.CotangentComplex.ExtendCoefficients

/-!
# The transitivity triangle on the diagonal polynomial tower

For any tower `A → B → C` let `P` be the standard polynomial resolution of `B` over `A`.
Resolve `C` over each `Pₙ` and take the diagonal `Q`. The sequence

`C ⊗[B] L_(B/A) → Ω[Q⁄A] ⊗[Q] C → L^Δ_(C/P)`

of cochain models is short exact. The left term computes derived extension of scalars by
K-flatness. The other two terms are the differential complex of `Q` over `A` and the
diagonal cotangent complex of the simplicial arrow `P → C`. Comparing these with the
discrete cotangent complexes is a separate question.
-/

public noncomputable section

open CategoryTheory Pretriangulated TauCeti
open CategoryTheory.SimplicialObject.Augmented

universe u w w'

namespace Algebra.CotangentComplex.Diagonal

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
  (P : SimplicialObject.Augmented (CommAlgCat.{u} A)) (b : P.right →ₐ[A] C)

/-- The differential sequence of the polynomial tower with its given simplicial terms. -/
abbrev rawSequence : ShortComplex (CochainComplex (ModuleCat.{u} C) ℤ) :=
  differentialTower.complexSequence (towerAlgebra P b) (towerInclusion P b)

/-- The first term is extension of the differential complex of `P`. -/
def leftIso : (complexBaseChange b.toRingHom).obj P.differentialsComplex ≅
    (rawSequence P b).X₁ :=
  P.extendDifferentialsComplexIso (C := CommAlgCat.of A C) b.toRingHom
    (towerInclusion P b ≫ (towerAlgebra P b).hom) (evaluation_inclusion P b) ≪≫
      (differentialTower.source (towerAlgebra P b) (towerInclusion P b)).differentialsComplexIso

/-- The middle term is the differential complex of the diagonal polynomial algebra. -/
def middleIso : (towerAlgebra P b).differentialsComplex ≅ (rawSequence P b).X₂ :=
  (towerAlgebra P b).differentialsComplexIso

/-- The last term is the diagonal cotangent complex of the simplicial arrow `P → C`. -/
def rightIso : (rawSequence P b).X₃ ≅
    (complex C).obj (tower ((toCommRingCat A).obj P) b.toRingHom) :=
  relativeComplexIso P b

section Transport

variable {D : Type*} [Category* D] [Limits.HasZeroMorphisms D]
  {X Y Z : D} (S : ShortComplex D) (e : X ≅ S.X₁) (f : Y ≅ S.X₂) (g : S.X₃ ≅ Z)

private lemma transport_zero :
    (e.hom ≫ S.f ≫ f.inv) ≫ (f.hom ≫ S.g ≫ g.hom) = 0 := by simp

private lemma transport_comm₁₂ :
    e.hom ≫ S.f = (e.hom ≫ S.f ≫ f.inv) ≫ f.hom := by simp

private lemma transport_comm₂₃ :
    f.hom ≫ S.g = (f.hom ≫ S.g ≫ g.hom) ≫ g.inv := by simp

end Transport

/-- The polynomial tower sequence with the three terms identified. -/
@[expose] def towerSequence : ShortComplex (CochainComplex (ModuleCat.{u} C) ℤ) where
  X₁ := (complexBaseChange b.toRingHom).obj P.differentialsComplex
  X₂ := (towerAlgebra P b).differentialsComplex
  X₃ := (complex C).obj (tower ((toCommRingCat A).obj P) b.toRingHom)
  f := (leftIso P b).hom ≫ (rawSequence P b).f ≫ (middleIso P b).inv
  g := (middleIso P b).hom ≫ (rawSequence P b).g ≫ (rightIso P b).hom
  zero := by exact transport_zero _ (leftIso P b) (middleIso P b) (rightIso P b)

/-- The terms and maps agree with the sequence constructed simplex by simplex. -/
def towerSequenceIso : towerSequence P b ≅ rawSequence P b :=
  ShortComplex.isoMk (leftIso P b) (middleIso P b) (rightIso P b).symm
    (transport_comm₁₂ _ (leftIso P b) (middleIso P b))
    (transport_comm₂₃ _ (middleIso P b) (rightIso P b))

/-- The sequence is short exact for any augmented simplicial algebra `P` and any `B → C`. -/
theorem towerSequence_shortExact : (towerSequence P b).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (towerSequenceIso P b)).mpr
    (differentialTower.complexSequence_shortExact _ _ (formallySmooth_towerInclusion P b))

section Standard

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

/-- The short exact sequence obtained from the standard resolution of `B` over `A`. -/
abbrev standardSequence : ShortComplex (CochainComplex (ModuleCat.{u} C) ℤ) :=
  towerSequence (resolution A B) (IsScalarTower.toAlgHom A B C)

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)] [HasDerivedCategory.{w'} (ModuleCat.{u} C)]

/-- The diagonal triangle, with the standard derived scalar extension as first vertex. -/
@[expose] def standardTriangle : Triangle (DerivedCategory (ModuleCat.{u} C)) :=
  let e := derivedExtendScalarsKFlatIso (algebraMap B C) (model A B)
  Triangle.mk (e.hom ≫ DerivedCategory.Q.map (standardSequence A B C).f)
    (DerivedCategory.Q.map (standardSequence A B C).g)
    (DerivedCategory.triangleOfSESδ (towerSequence_shortExact (resolution A B)
      (IsScalarTower.toAlgHom A B C)) ≫ e.inv⟦(1 : ℤ)⟧')

/-- For every tower the diagonal triangle is distinguished. -/
theorem standardTriangle_distinguished : standardTriangle A B C ∈ distTriang _ := by
  let e := derivedExtendScalarsKFlatIso (algebraMap B C) (model A B)
  have h : (standardSequence A B C).ShortExact := towerSequence_shortExact _ _
  refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished h) _
    (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · simp [standardTriangle, DerivedCategory.triangleOfSES, e]
    rfl
  · simp [standardTriangle, DerivedCategory.triangleOfSES]
  · change (DerivedCategory.triangleOfSESδ h ≫ e.inv⟦(1 : ℤ)⟧') ≫ e.hom⟦(1 : ℤ)⟧' =
      𝟙 _ ≫ DerivedCategory.triangleOfSESδ h
    erw [Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]

end Standard

end Algebra.CotangentComplex.Diagonal
