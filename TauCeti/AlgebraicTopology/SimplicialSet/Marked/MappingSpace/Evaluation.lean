/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Postcomp
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Diagram
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Extensions

/-!
# Evaluating extensions of marked diagrams on the diagonal

The two vertical composites in the lower square of Liu–Zheng (5.13) agree.
We prove this for arbitrary cosimplicial marked shapes with compatible maps
from the diagonal, with a general map of parameter shapes in place of a
boundary inclusion.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet

universe u

namespace TauCeti.MarkedSSet.mapSharp

variable {H D : SimplexCategory ⥤ MarkedSSet.{u}} {A B : SSet.{u}}

/-- Flat simplices with an extra diagram variable. -/
abbrev simplexProduct (B : SSet.{u}) :=
  SSet.stdSimplex.{u} ⋙ tensorLeft B ⋙ flat

/-- Restrict diagrams along a map of the extra variable. -/
def simplexProductMap (j : A ⟶ B) : simplexProduct A ⟶ simplexProduct B where
  app x := flat.map (j ▷ SSet.stdSimplex.obj x)
  naturality _ _ f := by
    change flat.map (A ◁ SSet.stdSimplex.map f) ≫ flat.map _ =
      flat.map _ ≫ flat.map (B ◁ SSet.stdSimplex.map f)
    rw [← flat.map_comp, ← flat.map_comp, whisker_exchange]

variable (Q : SSet.{u}) [Q.Quasicategory]

lemma precomp_eval {X Y : SSet.{u}} {V W : MarkedSSet.{u}}
    (d : Y ⟶ X) (k : V ⟶ W) (x : flat.obj (B ⊗ X) ⟶ W) (y : flat.obj (B ⊗ Y) ⟶ V)
    (e : flat.map (B ◁ d) ≫ x = y ≫ k) :
    precomp k (markEquivalences Q) ≫ precomp y _ ≫ toCurriedDiagram B Y Q =
      (precomp x _ ≫ toCurriedDiagram B X Q) ≫ core.map ((pre d).app ((ihom B).obj Q)) := by
  rw [Category.assoc, ← precomp_toCurriedDiagram, ← Category.assoc, ← precomp_comp,
    ← e, precomp_comp, Category.assoc]

/-- Read off a family of diagrams from a map of the diagonal into a larger shape. -/
def evaluate (δ : simplexProduct B ⟶ D) :
    presheaf D (markEquivalences Q) ⟶ diagramCore ((ihom B).obj Q) where
  app m := precomp (δ.app m.unop) _ ≫ toCurriedDiagram B (SSet.stdSimplex.obj m.unop) Q
  naturality m n f := precomp_eval Q (SSet.stdSimplex.map f.unop) (D.map f.unop)
    (δ.app m.unop) (δ.app n.unop) (δ.naturality f.unop)

private lemma precomp_param_eval {X : SSet.{u}} {V W : MarkedSSet.{u}}
    (k : V ⟶ W) (j : A ⟶ B) (a : flat.obj (A ⊗ X) ⟶ V) (b : flat.obj (B ⊗ X) ⟶ W)
    (e : a ≫ k = flat.map (j ▷ X) ≫ b) :
    (precomp b _ ≫ toCurriedDiagram B X Q) ≫ core.map ((ihom X).map ((pre j).app Q)) =
      precomp k (markEquivalences Q) ≫ precomp a _ ≫ toCurriedDiagram A X Q := by
  rw [Category.assoc, ← precomp_toCurriedDiagram_param, ← Category.assoc, ← precomp_comp,
    ← e, precomp_comp, Category.assoc]

@[reassoc]
lemma evaluate_mapTarget (i : H ⟶ D) (j : A ⟶ B)
    (a : simplexProduct A ⟶ H) (b : simplexProduct B ⟶ D)
    (e : a ≫ i = simplexProductMap j ≫ b) :
    evaluate Q b ≫ diagramCore.mapTarget ((pre j).app Q) =
      restrict i (markEquivalences Q) ≫ evaluate Q a :=
  NatTrans.ext (funext fun n => precomp_param_eval Q (X := SSet.stdSimplex.obj n.unop)
    (i.app n.unop) j (a.app n.unop) (b.app n.unop) (congr_app e n.unop))

end TauCeti.MarkedSSet.mapSharp
