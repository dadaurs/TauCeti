/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.HomotopyPullback
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component

/-!
# Homotopies and maps to the quasicategory of equivalences

A homotopy between maps `f g : K ⟶ Y` to a quasicategory whose components are equivalences is the
same as a map from `K` to the quasicategory of equivalences of `Y` with source `f` and target `g`.

## Main definitions

* `SSet.isom.ofHomotopy`: the map to the quasicategory of equivalences given by a homotopy.
* `SSet.isom.homotopy`: the homotopy given by a map to the quasicategory of equivalences.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.7 and §3.1.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {K Y : SSet.{u}}

private lemma ihomObj₀Equiv_curry_app {A : SSet.{u}} (F : A ⊗ K ⟶ Y) (x : K _⦋0⦌) :
    ihomObj₀Equiv A Y ((curry F).app _ x) = lift (𝟙 _) (const x) ≫ F := by
  rw [ihomObj₀Equiv_apply, ← const_comp, lift_curry_ihom_ev_app]

namespace isom

variable {f g : K ⟶ Y}

/-- The components of the family of arrows given by a homotopy. -/
private lemma edge_curry (H : K ⊗ Δ[1] ⟶ Y) (x : K _⦋0⦌) :
    (ihomObj₀Equiv _ Y ((curry ((β_ _ _).hom ≫ H)).app _ x)).app _
      (stdSimplex.edge 1 0 1 (Fin.zero_le _)) = yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) := by
  have h : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
    ext i
    fin_cases i <;> rfl
  rw [ihomObj₀Equiv_curry_app, h, ← yonedaEquiv_comp, Category.id_comp, ← Category.assoc,
    lift_braiding_hom]

/-- The map to the quasicategory of equivalences given by a homotopy whose components are
equivalences. -/
noncomputable def ofHomotopy (H : Homotopy f g) (hH : ∀ x, (H.component x).IsEquivalence) :
    K ⟶ isom Y :=
  Subcomplex.lift (curry ((β_ _ _).hom ≫ H.h)) ((range_le_isom_iff _).2 fun x ↦
    (Edge.isEquivalence_iff_of_edge_eq (by
      rw [Edge.mk'_edge, edge_curry, Homotopy.component_edge])).1 (hH x))

section

variable (H : Homotopy f g) (hH : ∀ x, (H.component x).IsEquivalence)

@[reassoc]
lemma ofHomotopy_ι : ofHomotopy H hH ≫ (isom Y).ι = curry ((β_ _ _).hom ≫ H.h) :=
  Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
lemma ofHomotopy_isomSource : ofHomotopy H hH ≫ isomSource Y = f := by
  rw [ofHomotopy_ι_assoc, curry_evalAt, ← Category.assoc, lift_braiding_hom]
  exact H.h₀

@[reassoc (attr := simp)]
lemma ofHomotopy_isomTarget : ofHomotopy H hH ≫ isomTarget Y = g := by
  rw [ofHomotopy_ι_assoc, curry_evalAt, ← Category.assoc, lift_braiding_hom]
  exact H.h₁

end

/-- The homotopy given by a map to the quasicategory of equivalences. -/
noncomputable def homotopy (h : K ⟶ isom Y) :
    Homotopy (h ≫ isomSource Y) (h ≫ isomTarget Y) :=
  .mk' ((β_ _ _).hom ≫ uncurry (h ≫ (isom Y).ι))
    (by
      rw [← Category.assoc h, ← curry_uncurry (h ≫ (isom Y).ι), curry_evalAt, uncurry_curry,
        ← lift_braiding_hom_assoc]
      rfl)
    (by
      rw [← Category.assoc h, ← curry_uncurry (h ≫ (isom Y).ι), curry_evalAt, uncurry_curry,
        ← lift_braiding_hom_assoc]
      rfl)

lemma homotopy_h (h : K ⟶ isom Y) :
    (homotopy h).h = (β_ _ _).hom ≫ uncurry (h ≫ (isom Y).ι) := (rfl)

lemma isEquivalence_component_homotopy (h : K ⟶ isom Y) (x : K _⦋0⦌) :
    ((homotopy h).component x).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((mem_isom_obj_zero_iff _).1 (h.app _ x).property)
  rw [Edge.mk'_edge, Homotopy.component_edge, ← edge_curry, homotopy_h,
    SymmetricCategory.symmetry_assoc, curry_uncurry]
  rfl

end isom

end SSet

end
