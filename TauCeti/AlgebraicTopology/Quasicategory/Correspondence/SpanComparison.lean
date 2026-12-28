/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MappingAnima
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Quasicategory

/-!
# Evaluation of the mapping anima comparison

The comparison sends a span to the correspondence defined by the same
interval diagram. More generally, it acts on parameterized spans by
reading the lower endpoint of each nested interval in the parameter.
Since both spaces are Kan it admits a simplicial homotopy inverse.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr.spanAnima

variable {K C : SSet.{u}} {n : SimplexCategory}

lemma run_projection (k : K.obj (op n)) :
    run k ≫ twistedArrowProjection.app K = lower n ≫ yonedaEquiv.symm k := by
  unfold run
  erw [Category.assoc, twistedArrowProjection.naturality, ← Category.assoc, Functor.id_map]
  have w : twistedArrowIso.inv.app n ≫ twistedArrowProjection.app (stdSimplex.obj n) =
      lower.{u} n := by
    ext m z
    obtain ⟨f, rfl⟩ := (Double.chainEquiv (m := m.unop) (n := n)).surjective z
    apply stdSimplex.objEquiv.injective
    change firstHalf.app m.unop ≫ Double.chainEquiv.{u}.symm (Double.chainEquiv f) = _
    rw [Equiv.symm_apply_apply]
    rfl
  erw [w]

variable [Quasicategory C] {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E)
  (x y : (corr C E) _⦋0⦌)

include hE in
lemma homEquiv_comp_comparison (g : K ⟶ spanAnima E (obj x) (obj y)) :
    homEquiv x y hE K (g ≫ comparison x y hE) = twistedArrowProjection.app K ≫ g := by
  rw [homEquiv_naturality, comparison, Equiv.apply_symm_apply]
  exact twistedArrowProjection.naturality g

include hE in
lemma family_comp_comparison (g : K ⟶ spanAnima E (obj x) (obj y)) :
    family (mappingSpace.familyEquiv x y (g ≫ comparison x y hE)).val =
      shape.obj ⦋1⦌ ◁ twistedArrowProjection.app K ≫
        (diagramAnima.homEquiv _ _ _ g).val := by
  have e := congrArg (fun f ↦ (diagramAnima.homEquiv _ _ _ f).val)
    (homEquiv_comp_comparison hE x y g)
  rw [diagramAnima.homEquiv_comp] at e
  simp only [homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at e
  exact e

include hE in
/-- Evaluation on any simplex of the parameter. -/
lemma comparison_simplex (g : K ⟶ spanAnima E (obj x) (obj y))
    (f : n ⟶ ⦋1⦌) (k : K.obj (op n)) :
    ((mappingSpace.familyEquiv x y (g ≫ comparison x y hE)).val.app (op n)
        (stdSimplex.objEquiv.symm f, k)).val =
      lift (shape.map f) (lower n ≫ yonedaEquiv.symm k) ≫ (diagramAnima.homEquiv _ _ _ g).val := by
  rw [← diagram_toTwistedArrow, ← raw_family, family_comp_comparison, diagram_raw,
    lift_whiskerLeft_assoc, run_projection]

include hE in
/-- The comparison preserves the interval diagram of each individual span. -/
lemma comparison_vertex (z : (spanAnima E (obj x) (obj y)) _⦋0⦌) :
    (mappingSpace.obj₀Equiv ((comparison x y hE).app _ z)).edge.val =
      ihomObj₀Equiv _ _ z.val.val.val := by
  let T := spanAnima E (obj x) (obj y)
  let k : T _⦋1⦌ := yonedaEquiv (const z : Δ[1] ⟶ T)
  have h := comparison_simplex hE x y (𝟙 T) (𝟙 _) k
  have hk : yonedaEquiv.symm k = const z := Equiv.symm_apply_apply yonedaEquiv (const z : Δ[1] ⟶ T)
  rw [Category.id_comp, mappingSpace.familyEquiv_apply, hk, comp_const, shape.map_id,
    diagramAnima.homEquiv_apply, Category.id_comp, ← ihomObj₀Equiv_app] at h
  rw [mappingSpace.obj₀Equiv_apply_edge]
  change (yonedaEquiv (ihomObj₀Equiv _ _
    (((comparison x y hE) ≫ ((corr C E).mappingSpace x y).ι).app _ z))).val = _
  rw [ihomObj₀Equiv_app]
  exact h

include hE in
/-- The span comparison has a simplicial homotopy inverse. -/
theorem exists_homotopy_inverse :
    ∃ r : ((corr C E).mappingSpace x y : SSet) ⟶ spanAnima E (obj x) (obj y),
      Nonempty (Homotopy (comparison x y hE ≫ r) (𝟙 _)) ∧
      Nonempty (Homotopy (r ≫ comparison x y hE) (𝟙 _)) := by
  have := corr.quasicategory hE
  exact (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).1
    (isWeakHomotopyEquivalence_comparison hE x y)

end SSet.corr.spanAnima
