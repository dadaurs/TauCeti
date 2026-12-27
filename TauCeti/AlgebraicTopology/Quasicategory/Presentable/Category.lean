/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Subcategory
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Data
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors

/-!
# The quasicategories of presentable quasicategories

We construct the subquasicategories PrL and PrR of Cat∞ by restricting its simplicial
presentation on objects and on functors. On the left we require preservation of small
colimits. On the right we require accessibility and a left adjoint. An object only
needs to admit a presentation, so a different choice of generators does not give a
different vertex.

Use `PrL.{w, w+1}` and `PrR.{w, w+1}` for the standard convention of small diagrams
in universe `w` and categories in the next universe. More generally the identifications
of vertices and edges work in any ambient universe `max w u`.

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.5.3.1.
-/

public section

open CategoryTheory SimplicialCategory Simplicial

universe w u

namespace SSet

open QCat

/-- The property of admitting a presentation with smallness bound `w`. -/
@[expose] def presentableObjects : ObjectProperty QCat.{u} :=
  fun C ↦ ∃ D : PresentableData.{w, u}, D.category = C

theorem presentableObjects_iff (C : QCat.{max w u}) :
    presentableObjects.{w} C ↔ IsPresentable.{w, u} C.obj :=
  PresentableData.exists_iff C

/-- The quasicategory of presentable quasicategories and colimit-preserving functors. -/
noncomputable abbrev PrL : SSet.{u + 1} :=
  CatInftyΔ.nerve presentableObjects.{w, u} preservesSmallColimits.{w}

/-- The quasicategory of presentable quasicategories and accessible right adjoints. -/
noncomputable abbrev PrR : SSet.{u + 1} :=
  CatInftyΔ.nerve presentableObjects.{w, u} accessibleRightAdjoints.{w}

/-- Inclusion of PrL into Cat∞. -/
noncomputable abbrev PrL.ι : PrL.{w, u} ⟶ catInfty :=
  CatInftyΔ.ι _ _

/-- Inclusion of PrR into Cat∞. -/
noncomputable abbrev PrR.ι : PrR.{w, u} ⟶ catInfty :=
  CatInftyΔ.ι _ _

namespace PresentableData

variable (D : PresentableData.{w, u})

/-- A chosen presentation determines a vertex of PrL. -/
noncomputable abbrev prLVertex : PrL.{w, u} _⦋0⦌ :=
  CatInftyΔ.vertex _ _ D.category ⟨D, rfl⟩

/-- A chosen presentation determines a vertex of PrR. -/
noncomputable abbrev prRVertex : PrR.{w, u} _⦋0⦌ :=
  CatInftyΔ.vertex _ _ D.category ⟨D, rfl⟩

end PresentableData

variable {A B : QCat.{max w u}}

namespace PrL

/-- Vertices of PrL are presentable quasicategories. -/
noncomputable def vertexEquiv :
    PrL.{w, max w u} _⦋0⦌ ≃ {X : QCat.{max w u} // IsPresentable.{w, u} X.obj} :=
  (CatInftyΔ.objEquiv _ _).trans (Equiv.subtypeEquivRight fun C ↦ presentableObjects_iff C)

variable [IsPresentable.{w, u} A.obj] [IsPresentable.{w, u} B.obj]

/-- A presentable quasicategory as a vertex of PrL. -/
noncomputable abbrev vertex (C : QCat.{max w u}) [IsPresentable.{w, u} C.obj] :
    PrL.{w, max w u} _⦋0⦌ :=
  CatInftyΔ.vertex _ _ C ((presentableObjects_iff.{w, u} C).2 inferInstance)

@[simp]
theorem vertexEquiv_vertex : vertexEquiv.{w, u} (vertex.{w, u} A) = ⟨A, inferInstance⟩ := by
  rw [vertexEquiv, Equiv.trans_apply, vertex, CatInftyΔ.objEquiv_vertex]
  rfl

lemma ι_app_vertex : ι.{w, max w u}.app _ (vertex.{w, u} A) =
    (SimplicialNerve.vertexEquiv _).symm (CatInftyΔ.ofQCat A) :=
  CatInftyΔ.ι_app_vertex _ _ _ _

/-- The edges of PrL between two vertices are the small-colimit-preserving functors. -/
noncomputable def edgeEquiv :
    Edge (vertex.{w, u} A) (vertex.{w, u} B) ≃
      {F : A ⟶ B // PreservesColimitsOfSize.{w, u} F.hom} :=
  (CatInftyΔ.edgeEquiv _ _ _ _).trans (Equiv.subtypeEquivRight fun F ↦
    preservesSmallColimits_iff F)

/-- The functor associated to an edge is its underlying functor in Cat∞. -/
theorem edgeEquiv_val (e : Edge (vertex.{w, u} A) (vertex.{w, u} B)) :
    (edgeEquiv e).val = CatInftyΔ.toQCat.map (SimplicialNerve.homEquiv
      ((e.map ι).ofEq ι_app_vertex ι_app_vertex)) :=
  CatInftyΔ.edgeEquiv_val _ _ _ _ e

/-- The mapping spaces in the simplicial presentation of PrL are the cores of the
quasicategories of colimit-preserving functors. -/
noncomputable def sHomIso :
    sHom (CatInftyΔ.objMk presentableObjects.{w} preservesSmallColimits.{w} A
      ((presentableObjects_iff.{w, u} A).2 inferInstance))
      (CatInftyΔ.objMk _ _ B ((presentableObjects_iff.{w, u} B).2 inferInstance)) ≅
      ((presentableLeftFunctors.{w} A B : SSet).core : SSet) :=
  CatInftyΔ.sHomIso _ _ _ _

end PrL

namespace PrR

/-- Vertices of PrR are presentable quasicategories. -/
noncomputable def vertexEquiv :
    PrR.{w, max w u} _⦋0⦌ ≃ {X : QCat.{max w u} // IsPresentable.{w, u} X.obj} :=
  (CatInftyΔ.objEquiv _ _).trans (Equiv.subtypeEquivRight fun C ↦ presentableObjects_iff C)

variable [IsPresentable.{w, u} A.obj] [IsPresentable.{w, u} B.obj]

/-- A presentable quasicategory as a vertex of PrR. -/
noncomputable abbrev vertex (C : QCat.{max w u}) [IsPresentable.{w, u} C.obj] :
    PrR.{w, max w u} _⦋0⦌ :=
  CatInftyΔ.vertex _ _ C ((presentableObjects_iff.{w, u} C).2 inferInstance)

@[simp]
theorem vertexEquiv_vertex : vertexEquiv.{w, u} (vertex.{w, u} A) = ⟨A, inferInstance⟩ := by
  rw [vertexEquiv, Equiv.trans_apply, vertex, CatInftyΔ.objEquiv_vertex]
  rfl

lemma ι_app_vertex : ι.{w, max w u}.app _ (vertex.{w, u} A) =
    (SimplicialNerve.vertexEquiv _).symm (CatInftyΔ.ofQCat A) :=
  CatInftyΔ.ι_app_vertex _ _ _ _

/-- The edges of PrR between two vertices are the accessible right adjoints. -/
noncomputable def edgeEquiv :
    Edge (vertex.{w, u} A) (vertex.{w, u} B) ≃
      {G : A ⟶ B // IsAccessibleFunctor.{w} G.hom ∧ Bicategory.IsRightAdjoint G} :=
  CatInftyΔ.edgeEquiv _ _ _ _

/-- The functor associated to an edge is its underlying functor in Cat∞. -/
theorem edgeEquiv_val (e : Edge (vertex.{w, u} A) (vertex.{w, u} B)) :
    (edgeEquiv e).val = CatInftyΔ.toQCat.map (SimplicialNerve.homEquiv
      ((e.map ι).ofEq ι_app_vertex ι_app_vertex)) :=
  CatInftyΔ.edgeEquiv_val _ _ _ _ e

/-- The mapping spaces in the simplicial presentation of PrR are the cores of the
quasicategories of accessible right adjoints. -/
noncomputable def sHomIso :
    sHom (CatInftyΔ.objMk presentableObjects.{w} accessibleRightAdjoints.{w} A
      ((presentableObjects_iff.{w, u} A).2 inferInstance))
      (CatInftyΔ.objMk _ _ B ((presentableObjects_iff.{w, u} B).2 inferInstance)) ≅
      ((presentableRightFunctors.{w} A B : SSet).core : SSet) :=
  CatInftyΔ.sHomIso _ _ _ _

end PrR

end SSet
