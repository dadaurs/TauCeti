/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.ParameterRegion
public import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Evaluating sharp families on a flat shape

A sharp family on a flat shape is equivalently a map to the core of the
diagram quasicategory. The description is natural under restriction of the
shape and change of parameter. For a product shape, one can curry the first
variable to obtain a family of diagrams valued in a functor quasicategory.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed SSet Simplicial

universe u

namespace TauCeti.MarkedSSet.mapSharp

variable {R S X Y Q A B : SSet.{u}} [Q.Quasicategory]

/-- Sharp families on a flat shape are the marked maps out of the corresponding
product with the sharp parameter. -/
def flatHomEquiv (R X Q : SSet.{u}) [Q.Quasicategory] :
    (sharp.obj R ⊗ flat.obj X ⟶ markEquivalences Q) ≃
      {f : R ⊗ X ⟶ Q // IsSharp f} where
  toFun f := ⟨f.hom, (isSharp_iff _).2 fun e x =>
    f.map_mem_marked (e := (e, X.σ 0 x)) ⟨trivial, x, rfl⟩⟩
  invFun f := ⟨f.val, by
    rintro ⟨e, x⟩ ⟨_, y, hy⟩
    change X.σ 0 y = x at hy
    subst x
    exact (isSharp_iff _).1 f.property e y⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Interpret a parameterized sharp map on a flat shape as a family in the core. -/
def diagramEquiv (R X Q : SSet.{u}) [Q.Quasicategory] :
    (R ⟶ (mapSharp (flat.obj X)).obj (markEquivalences Q)) ≃
      (R ⟶ ((ihom X).obj Q).core) :=
  ((adjunction _).homEquiv _ _).symm.trans
    ((flatHomEquiv R X Q).trans (sharpEquiv R X Q))

variable (f : R ⟶ (mapSharp (flat.obj X)).obj (markEquivalences Q))

lemma diagramEquiv_precomp (d : Y ⟶ X) :
    diagramEquiv R Y Q (f ≫ precomp (flat.map d) _) =
      diagramEquiv R X Q f ≫ core.map ((pre d).app Q) := by
  unfold diagramEquiv
  simp only [Equiv.trans_apply, homEquiv_symm_precomp]
  exact sharpEquiv_whiskerLeft (flatHomEquiv _ _ _
    (((adjunction _).homEquiv _ _).symm f)).property d

lemma diagramEquiv_comp (a : S ⟶ R) :
    diagramEquiv S X Q (a ≫ f) = a ≫ diagramEquiv R X Q f := by
  unfold diagramEquiv
  simp only [Equiv.trans_apply, Adjunction.homEquiv_naturality_left_symm]
  exact sharpEquiv_whiskerRight (flatHomEquiv _ _ _
    (((adjunction _).homEquiv _ _).symm f)).property a

/-- The comparison map from the sharp mapping space to the diagram core. -/
def toDiagram (X Q : SSet.{u}) [Q.Quasicategory] :
    (mapSharp (flat.obj X)).obj (markEquivalences Q) ⟶ ((ihom X).obj Q).core :=
  diagramEquiv _ X Q (𝟙 _)

lemma comp_toDiagram : f ≫ toDiagram X Q = diagramEquiv R X Q f := by
  rw [toDiagram, ← diagramEquiv_comp, Category.comp_id]

instance (X Q : SSet.{u}) [Q.Quasicategory] : IsIso (toDiagram X Q) := by
  let g := (diagramEquiv _ X Q).symm (𝟙 _)
  have hg : g ≫ toDiagram X Q = 𝟙 _ := by
    rw [comp_toDiagram, show g = _ from rfl, Equiv.apply_symm_apply]
  refine ⟨g, ?_, hg⟩
  apply (diagramEquiv _ X Q).injective
  rw [← comp_toDiagram, Category.assoc, hg, Category.comp_id]
  rfl

@[reassoc]
lemma precomp_toDiagram (Q : SSet.{u}) [Q.Quasicategory] (d : Y ⟶ X) :
    precomp (flat.map d) (markEquivalences Q) ≫ toDiagram Y Q =
      toDiagram X Q ≫ core.map ((pre d).app Q) := by
  rw [comp_toDiagram, toDiagram, ← diagramEquiv_precomp, Category.id_comp]

/-- A sharp mapping space on a product as the core of a functor quasicategory. -/
def toCurriedDiagram (B X Q : SSet.{u}) [Q.Quasicategory] :
    (mapSharp (flat.obj (B ⊗ X))).obj (markEquivalences Q) ⟶
      ((ihom X).obj ((ihom B).obj Q)).core :=
  toDiagram _ _ ≫ core.map (ihomCurryIso B X Q).hom

@[reassoc]
lemma precomp_toCurriedDiagram (B Q : SSet.{u}) [Q.Quasicategory] (d : Y ⟶ X) :
    precomp (flat.map (B ◁ d)) (markEquivalences Q) ≫ toCurriedDiagram B Y Q =
      toCurriedDiagram B X Q ≫ core.map ((pre d).app ((ihom B).obj Q)) := by
  rw [toCurriedDiagram, precomp_toDiagram_assoc, toCurriedDiagram, Category.assoc,
    ← core.map_comp, ← core.map_comp, pre_whiskerLeft_app_comp_ihomCurryIso_hom]

@[reassoc]
lemma precomp_toCurriedDiagram_param (X Q : SSet.{u}) [Q.Quasicategory] (j : A ⟶ B) :
    precomp (flat.map (j ▷ X)) (markEquivalences Q) ≫ toCurriedDiagram A X Q =
      toCurriedDiagram B X Q ≫ core.map ((ihom X).map ((pre j).app Q)) := by
  rw [toCurriedDiagram, precomp_toDiagram_assoc, toCurriedDiagram, Category.assoc,
    ← core.map_comp, ← core.map_comp]
  congr 2
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, uncurry_natural_right,
    uncurry_pre_app, ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_left_assoc]

end TauCeti.MarkedSSet.mapSharp
