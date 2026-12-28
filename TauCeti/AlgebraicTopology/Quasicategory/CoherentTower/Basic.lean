/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.IsoInserter
public import TauCeti.AlgebraicTopology.Quasicategory.Product

/-!
# Compatible sections over a graph

For a diagram of simplicial sets indexed by a directed graph, a coherent section has an
object at each vertex and a coherent isomorphism for each edge. All higher simplices are
parametrized families of such data. We construct the representing simplicial set as an
iso-inserter of two maps between products and show that it is a quasicategory if the
values of the diagram are quasicategories.

The intended graphs are finite strings and the inverse sequence of Scholze, *Geometry
and Higher Category Theory*, Definition 6.1. Comparisons along the generating edges
are independent. No relations between paths are imposed.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalClosed Simplicial

namespace SSet

/-- A diagram given on the generating edges of a free category. -/
structure SectionDiagram (V E : Type) where
  /-- Source of each edge. -/
  src : E → V
  /-- Target of each edge. -/
  tgt : E → V
  /-- Simplicial sets at the vertices. -/
  obj : V → SSet.{u}
  /-- Transition maps. -/
  map : ∀ e, obj (src e) ⟶ obj (tgt e)

namespace SectionDiagram

open coherentIso

variable {V E : Type} (D : SectionDiagram.{u} V E)

/-- Select the values at the target vertices. -/
noncomputable def targets : ∏ᶜ D.obj ⟶ ∏ᶜ (fun e ↦ D.obj (D.tgt e)) :=
  Pi.lift fun e ↦ Pi.π D.obj (D.tgt e)

/-- Apply each transition to the value at its source. -/
noncomputable def restrictions : ∏ᶜ D.obj ⟶ ∏ᶜ (fun e ↦ D.obj (D.tgt e)) :=
  Pi.lift fun e ↦ Pi.π D.obj (D.src e) ≫ D.map e

@[reassoc (attr := simp)]
lemma targets_π (e : E) :
    D.targets ≫ Pi.π (fun i ↦ D.obj (D.tgt i)) e = Pi.π D.obj (D.tgt e) := by
  simp [targets]

@[reassoc (attr := simp)]
lemma restrictions_π (e : E) :
    D.restrictions ≫ Pi.π (fun i ↦ D.obj (D.tgt i)) e = Pi.π D.obj (D.src e) ≫ D.map e := by
  simp [restrictions]

/-- The simplicial set of sections with coherent comparisons. -/
noncomputable abbrev sections : SSet.{u} := isoInserter D.targets D.restrictions

instance [∀ i, Quasicategory (D.obj i)] : Quasicategory D.sections := by
  unfold sections
  infer_instance

/-- Evaluation of sections at a vertex. -/
noncomputable def ev (i : V) : D.sections ⟶ D.obj i :=
  isoInserter.forget D.targets D.restrictions ≫ Pi.π D.obj i

/-- The coherent isomorphism along an edge, with the whole section as parameter. -/
noncomputable def step (e : E) : D.sections ⟶ (ihom coherentIso).obj (D.obj (D.tgt e)) :=
  isoInserter.path D.targets D.restrictions ≫
    (ihom coherentIso).map (Pi.π (fun j ↦ D.obj (D.tgt j)) e)

@[reassoc (attr := simp)]
lemma step_source (e : E) : D.step e ≫ evalAt x₀ _ = D.ev (D.tgt e) := by
  rw [step, Category.assoc, ihom_map_evalAt, isoInserter.path_source_assoc]
  simp [ev]

@[reassoc (attr := simp)]
lemma step_target (e : E) : D.step e ≫ evalAt x₁ _ = D.ev (D.src e) ≫ D.map e := by
  rw [step, Category.assoc, ihom_map_evalAt, isoInserter.path_target_assoc]
  simp [ev]

variable {K : SSet.{u}}

/-- An arbitrary simplicially parametrized collection of objects and comparisons. -/
@[ext]
structure Family (K : SSet.{u}) where
  /-- The levelwise functors. -/
  obj : ∀ i, K ⟶ D.obj i
  /-- Coherent identifications along the generating edges. -/
  path : ∀ e, K ⟶ (ihom coherentIso).obj (D.obj (D.tgt e))
  /-- Source of the identification. -/
  source : ∀ e, path e ≫ evalAt x₀ _ = obj (D.tgt e)
  /-- Target of the identification. -/
  target : ∀ e, path e ≫ evalAt x₁ _ = obj (D.src e) ≫ D.map e

variable {D}

namespace Family

/-- Assemble the individual paths into a path in the product. -/
noncomputable def comparisons (F : D.Family K) :
    K ⟶ (ihom coherentIso).obj (∏ᶜ (fun e ↦ D.obj (D.tgt e))) :=
  curry (Pi.lift (fun e ↦ uncurry (F.path e)))

@[reassoc (attr := simp)]
lemma comparisons_π (F : D.Family K) (e : E) :
    F.comparisons ≫ (ihom coherentIso).map (Pi.π (fun i ↦ D.obj (D.tgt i)) e) =
      F.path e := by
  rw [comparisons, ← curry_natural_right, limit.lift_π, Fan.mk_π_app, curry_uncurry]

/-- Assemble a coherent family into a single map to the simplicial set of sections. -/
noncomputable def lift (F : D.Family K) : K ⟶ D.sections :=
  isoInserter.lift (f := D.targets) (g := D.restrictions) (Pi.lift F.obj) F.comparisons
    (Pi.hom_ext _ _ fun e ↦ by
      rw [Category.assoc, ← ihom_map_evalAt, comparisons_π_assoc, F.source]
      simp)
    (Pi.hom_ext _ _ fun e ↦ by
      rw [Category.assoc, ← ihom_map_evalAt, comparisons_π_assoc, F.target]
      simp)

@[reassoc (attr := simp)]
lemma lift_ev (F : D.Family K) (i : V) : F.lift ≫ D.ev i = F.obj i := by
  simp [lift, ev]

@[reassoc (attr := simp)]
lemma lift_step (F : D.Family K) (e : E) : F.lift ≫ D.step e = F.path e := by
  simp [lift, step]

end Family

@[ext]
lemma hom_ext {f g : K ⟶ D.sections}
    (h : ∀ i, f ≫ D.ev i = g ≫ D.ev i)
    (p : ∀ e, f ≫ D.step e = g ≫ D.step e) : f = g := by
  apply isoInserter.hom_ext
  · apply Pi.hom_ext
    intro i
    simpa only [ev, Category.assoc] using h i
  · apply uncurry_injective
    apply Pi.hom_ext
    intro e
    rw [← uncurry_natural_right, ← uncurry_natural_right]
    simp only [Category.assoc]
    exact congrArg uncurry (p e)

/-- Maps to sections classify compatible families, including for higher simplices. -/
noncomputable def homEquiv (D : SectionDiagram.{u} V E) (K : SSet.{u}) :
    (K ⟶ D.sections) ≃ D.Family K where
  toFun f :=
    { obj i := f ≫ D.ev i
      path e := f ≫ D.step e
      source e := by simp
      target e := by simp }
  invFun F := F.lift
  left_inv f := hom_ext (fun i ↦ Family.lift_ev _ i) (fun e ↦ Family.lift_step _ e)
  right_inv F := Family.ext (funext F.lift_ev) (funext F.lift_step)

end SectionDiagram

end SSet
