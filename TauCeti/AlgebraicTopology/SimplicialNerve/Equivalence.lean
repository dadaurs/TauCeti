/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Equivalences in the simplicial nerve detected by restriction

A morphism `f : x ⟶ y` of a simplicial category for which the restriction maps from the mapping
simplicial sets out of `y` to those out of `x` are trivial fibrations is an equivalence in the
simplicial nerve.

## Main results

* `CategoryTheory.SimplicialNerve.isEquivalence_edgeMk_of_rlp`.

## References

* J. Lurie, *Higher Topos Theory*, §1.1.5.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory

universe v u

/-- Edges between lifts of the end points lift along trivial fibrations. -/
lemma SSet.exists_edge_map_eq_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet).rlp p) {a b : X _⦋0⦌}
    (e : Y.Edge (p.app _ a) (p.app _ b)) : ∃ e' : X.Edge a b, e'.map p = e := by
  have := hp (SSet.boundary.{u} 1).ι (inferInstanceAs (Mono _))
  have sq : CommSq (boundary.descOne a b) (SSet.boundary.{u} 1).ι p
      (yonedaEquiv.symm e.edge) := by
    refine ⟨boundary.isPushout_ι_one_ι_zero.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, boundary.ι_one_comp_descOne, boundary.ι_ι_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp]
      exact congrArg _ e.src_eq.symm
    · rw [← Category.assoc, boundary.ι_zero_comp_descOne, boundary.ι_ι_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp]
      exact congrArg _ e.tgt_eq.symm
  obtain ⟨l, hl, hl'⟩ : ∃ l, (SSet.boundary.{u} 1).ι ≫ l = boundary.descOne a b ∧
      l ≫ p = yonedaEquiv.symm e.edge := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hδ (j : Fin 2) : X.δ j (yonedaEquiv l) =
      yonedaEquiv (boundary.ι j ≫ boundary.descOne a b) := by
    rw [← hl, boundary.ι_ι_assoc, ← yonedaEquiv.symm_apply_apply l,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨⟨yonedaEquiv l, (hδ 1).trans ?_, (hδ 0).trans ?_⟩, Edge.ext ?_⟩
  · rw [boundary.ι_one_comp_descOne, Equiv.apply_symm_apply]
  · rw [boundary.ι_zero_comp_descOne, Equiv.apply_symm_apply]
  · exact (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv hl').trans
      (Equiv.apply_symm_apply _ _))

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A morphism of a simplicial category along which restriction of morphisms is a trivial fibration
is an equivalence in the simplicial nerve. -/
theorem isEquivalence_edgeMk_of_rlp [(SimplicialNerve C).Quasicategory] {x y : C} {f : x ⟶ y}
    (h : ∀ z, (MorphismProperty.monomorphisms SSet).rlp (eHomWhiskerRight SSet f z)) :
    (edgeMk f).IsEquivalence := by
  have key {z : C} (g : y ⟶ z) : (eHomWhiskerRight SSet f z).app _ (homEquiv' y z g) =
      homEquiv' x z (f ≫ g) := by
    rw [homEquiv'_comp]
    rfl
  obtain ⟨g, hg⟩ := SSet.app_surjective_of_rlp_monomorphisms (h x) (op ⦋0⦌) (homEquiv' x x (𝟙 x))
  obtain ⟨g, rfl⟩ := (homEquiv' y x).surjective g
  rw [key] at hg
  obtain ⟨e, -⟩ := SSet.exists_edge_map_eq_of_rlp (h y) (a := homEquiv' y y (𝟙 y))
    (b := homEquiv' y y (g ≫ f)) (.ofEq (.id (homEquiv' x y f)) (by rw [key, Category.comp_id])
      (by rw [key, ← Category.assoc, (homEquiv' x x).injective hg, Category.id_comp]))
  exact isEquivalence_edgeMk (.ofEq (.id _) rfl hg.symm) e

end CategoryTheory.SimplicialNerve
