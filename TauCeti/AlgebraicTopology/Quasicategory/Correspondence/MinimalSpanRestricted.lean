/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapImage
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanFull
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanPredicate
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanWideComparison

/-!
# Span comparison with a prescribed class of correspondences

The span comparison is a bijection on vertices. It therefore gives weak
equivalences also after imposing an arbitrary additional condition on the
span diagrams, on one side, and the same condition on the vertices of
the mapping space on the other.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr.spanAnima

variable {C K : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  (hE : IsGeometricSetup C E) (x y : (corr C E) _⦋0⦌)

include hE in
/-- On vertices the comparison identifies an individual span with that same edge. -/
theorem comparison_bijective :
    Function.Bijective fun z : (spanAnima E (obj x) (obj y)) _⦋0⦌ ↦
      (comparison x y hE).app _ z := by
  constructor
  · intro z w h
    apply (diagramAnima.obj₀Equiv _ _ _).injective
    apply Subtype.ext
    exact (comparison_vertex hE x y z).symm.trans
      ((congrArg (fun a : ((corr C E).mappingSpace x y : SSet) _⦋0⦌ ↦
         (mappingSpace.obj₀Equiv a).edge.val) h).trans
        (comparison_vertex hE x y w))
  · intro v
    let t := mappingSpace.obj₀Equiv v
    have ht : boundary.descOne (tip 0) (tip 1) ≫ t.edge.val =
        boundary.descOne (obj x) (obj y) := by
      rw [descOne_postcomp]
      congr 1
      · exact Eq.trans (congrArg (t.edge.val.app _) (ComposableArrows.ext₀ rfl))
          (congrArg obj t.src_eq)
      · exact Eq.trans (congrArg (t.edge.val.app _) (ComposableArrows.ext₀ rfl))
          (congrArg obj t.tgt_eq)
    let d := diagramAnima.obj₀Equiv (boundary.descOne (tip 0) (tip 1))
      (boundary.descOne (obj x) (obj y)) (fun f ↦ yonedaEquiv (right ≫ f) ∈ E)
    let a : {f : shape.obj ⦋1⦌ ⟶ C // boundary.descOne (tip 0) (tip 1) ≫ f =
        boundary.descOne (obj x) (obj y) ∧ yonedaEquiv (right ≫ f) ∈ E} :=
      ⟨t.edge.val, ht, sndLeg_mem _⟩
    refine ⟨d.symm a, mappingSpace.obj₀Equiv.injective (Edge.ext (Subtype.ext ?_))⟩
    exact (comparison_vertex hE x y _).trans (congrArg Subtype.val (d.apply_symm_apply a))

variable (R : (shape.obj ⦋1⦌ ⟶ C) → Prop)

/-- Admissible spans satisfying a further condition. -/
noncomputable abbrev restrictedAnima :=
  diagramAnima (boundary.descOne (tip 0) (tip 1)) (boundary.descOne (obj x) (obj y))
    (fun f ↦ R f ∧ yonedaEquiv (right ≫ f) ∈ E)

/-- The full part of the mapping space selected by a predicate on span diagrams. -/
noncomputable abbrev restrictedSpace := mappingSpace.onEdges x y {s | R s.val}

include hE in
lemma restricted_condition (z : (spanAnima E (obj x) (obj y)) _⦋0⦌) :
    R (diagramAnima.obj₀Equiv _ _ _ z).val ↔
      (mappingSpace.obj₀Equiv ((comparison x y hE).app _ z)).edge ∈ {s | R s.val} := by
  rw [Set.mem_ofPred, comparison_vertex]
  rfl

/-- The comparison restricted to a class of span diagrams. -/
noncomputable def restrictedComparison (hE : IsGeometricSetup C E) :
    restrictedAnima x y R ⟶ restrictedSpace x y R :=
  (diagramAnima.andIso (boundary.descOne (tip 0) (tip 1))
    (boundary.descOne (obj x) (obj y)) (fun f ↦ yonedaEquiv (right ≫ f) ∈ E) R).hom ≫
    fullEnhancedSubcategory.map (comparison x y hE) (fun z ↦ (restricted_condition hE x y R z).1)

include hE in
theorem isWeakHomotopyEquivalence_restrictedComparison :
    IsWeakHomotopyEquivalence (restrictedComparison x y R hE) := by
  have := corr.quasicategory hE
  have := isWeakHomotopyEquivalence_comparison hE x y
  have := fullEnhancedSubcategory.isWeakHomotopyEquivalence_map (comparison x y hE)
    (P := fun z ↦ R (diagramAnima.obj₀Equiv _ _ _ z).val)
    (Q := fun z ↦ R (mappingSpace.obj₀Equiv z).edge.val)
    (comparison_bijective hE x y).surjective (restricted_condition hE x y R)
  unfold restrictedComparison
  exact @IsWeakHomotopyEquivalence.comp _ _ _ _ _ inferInstance this

include hE in
lemma family_restrictedComparison (g : K ⟶ restrictedAnima x y R) :
    family (mappingSpace.familyEquiv x y (g ≫ restrictedComparison x y R hE ≫
      (restrictedSpace x y R).ι)).val =
      shape.obj ⦋1⦌ ◁ twistedArrowProjection.app K ≫
        (diagramAnima.homEquiv _ _ _ g).val := by
  unfold restrictedComparison restrictedSpace mappingSpace.onEdges
  rw [Category.assoc, fullEnhancedSubcategory.map_ι, ← Category.assoc, ← Category.assoc,
    family_comp_comparison, Category.assoc g, diagramAnima.homEquiv_andIso]

end SSet.corr.spanAnima
