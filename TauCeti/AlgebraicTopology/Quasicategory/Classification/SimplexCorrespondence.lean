/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Gluing
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SimplexCone
public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.HoFunctor
public import TauCeti.CategoryTheory.HomCorrespondence
import TauCeti.AlgebraicTopology.Quasicategory.Classification.NerveDiagram
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Descent of natural correspondences along the last vertex map

Every morphism of the homotopy category of a quasicategory `K` is represented by an edge `e`, hence
by the cospan `⟨x⟩ ⟶ ⟨e⟩ ⟵ ⟨y⟩` of simplices, whose second leg preserves last vertices. Therefore
natural correspondences between morphisms which are defined on the category of simplices of `K`
descend to the homotopy category of `K`.

## Main results

* `SSet.SimplexIndex.exists_zigzag`: the representation of morphisms by cospans of simplices.
* `SSet.SimplexIndex.descendCorrespondence`: descent of natural correspondences.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet.SimplexIndex

open HomotopyCategory

variable {K : SSet.{u}}

/-- The inclusion of the first vertex of an edge. -/
@[expose]
def edgeSource {x y : K _⦋0⦌} (e : Edge x y) : vertex x ⟶ ofSimplex e.edge :=
  homMk (SimplexCategory.δ 1).op e.src_eq

/-- The inclusion of the last vertex of an edge. -/
@[expose]
def edgeTarget {x y : K _⦋0⦌} (e : Edge x y) : vertex y ⟶ ofSimplex e.edge :=
  homMk (SimplexCategory.δ 0).op e.tgt_eq

private lemma lastVertex_app_edgeMk {t t' : SimplexIndex K} (f : t ⟶ t') (φ : ⦋1⦌ ⟶ t'.dim.unop)
    (h₀ : φ.toOrderHom 0 = (Hom.op f).unop.toOrderHom (Fin.last _))
    (h₁ : φ.toOrderHom 1 = Fin.last _) :
    (lastVertex K).app (op ⦋1⦌) (nerve.edgeMk f).edge = K.map φ.op t'.val := by
  refine (lastVertex_app_eq_map (𝟭 _) (ofSimplex (X := nerve (SimplexIndex K)) (n := op ⦋1⦌)
    (nerve.edgeMk f).edge)).trans ?_
  refine congrArg (fun ψ : ⦋1⦌ ⟶ t'.dim.unop ↦ K.map ψ.op t'.val) ?_
  ext i : 3
  refine (ComposableArrows.lastVertices_toOrderHom_apply _ i).trans ?_
  fin_cases i
  · exact h₀.symm
  · exact h₁.symm

lemma lastVertex_app_edgeSource {x y : K _⦋0⦌} (e : Edge x y) :
    (lastVertex K).app (op ⦋1⦌) (nerve.edgeMk (edgeSource e)).edge = e.edge :=
  (lastVertex_app_edgeMk (edgeSource e) (𝟙 _) rfl rfl).trans
    (ConcreteCategory.congr_hom (K.map_id _) _)

lemma lastVertex_app_edgeTarget {x y : K _⦋0⦌} (e : Edge x y) :
    (lastVertex K).app (op ⦋1⦌) (nerve.edgeMk (edgeTarget e)).edge = K.σ 0 y := by
  refine (lastVertex_app_edgeMk (edgeTarget e) (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0)
    rfl rfl).trans ?_
  exact (K.map_comp_apply (SimplexCategory.δ 0).op (SimplexCategory.σ 0).op e.edge).trans
    (congrArg (K.σ 0) e.tgt_eq)

private lemma homMk_comp_eq_of_degenerate {x y y' : K _⦋0⦌} {e : Edge x y} {d : Edge y y'}
    {f : Edge x y'} (hd : d.edge = K.σ 0 y) (hf : f.edge = e.edge) :
    IsIso (HomotopyCategory.homMk d) ∧
      HomotopyCategory.homMk e ≫ HomotopyCategory.homMk d = HomotopyCategory.homMk f := by
  obtain rfl : y = y' := (Edge.id y).tgt_eq.symm.trans
    ((congrArg (K.δ 0) ((Edge.id_edge y).trans hd.symm)).trans d.tgt_eq)
  obtain rfl : d = .id y := Edge.ext (hd.trans (Edge.id_edge y).symm)
  obtain rfl : f = e := Edge.ext hf
  rw [homMk_id]
  exact ⟨inferInstance, Category.comp_id _⟩

/-- Morphisms of the homotopy category are represented by cospans of simplices. -/
lemma exists_zigzag [K.Quasicategory] {x y : K _⦋0⦌}
    (f : (nerveHoFunctor (lastVertex K)).obj (vertex x) ⟶
      (nerveHoFunctor (lastVertex K)).obj (vertex y)) :
    ∃ (z : SimplexIndex K) (u : vertex x ⟶ z) (v : vertex y ⟶ z),
      IsIso ((nerveHoFunctor (lastVertex K)).map v) ∧
        f ≫ (nerveHoFunctor (lastVertex K)).map v = (nerveHoFunctor (lastVertex K)).map u := by
  obtain ⟨e, rfl⟩ := homMk_surjective f
  let e' : Edge x y := e.ofEq (lastVertex_app_vertex x) (lastVertex_app_vertex y)
  have he' : e'.edge = e.edge :=
    Edge.ofEq_edge _ (lastVertex_app_vertex x) (lastVertex_app_vertex y)
  refine ⟨_, edgeSource e', edgeTarget e', homMk_comp_eq_of_degenerate ?_ ?_⟩
  · exact (Edge.map_edge _ _).trans ((lastVertex_app_edgeTarget e').trans
      (congrArg (K.σ 0) (lastVertex_app_vertex y).symm))
  · exact (Edge.map_edge _ _).trans ((lastVertex_app_edgeSource e').trans he')

/-- **Descent of natural correspondences along the last vertex map.** -/
noncomputable def descendCorrespondence [K.Quasicategory] {C D : Type*} [Category* C] [Category* D]
    {E : K.HomotopyCategory ⥤ C} {F : K.HomotopyCategory ⥤ D} {c : C} {d : D}
    (H : HomCorrespondence (nerveHoFunctor (lastVertex K) ⋙ E)
      (nerveHoFunctor (lastVertex K) ⋙ F) c d) :
    HomCorrespondence E F c d :=
  H.descend _ (fun x ↦ vertex (objEquiv x))
    (fun x ↦ eqToIso ((congrArg HomotopyCategory.mk (lastVertex_app_vertex _)).trans
      (objEquiv.symm_apply_apply x))) exists_zigzag

end SSet.SimplexIndex

end
