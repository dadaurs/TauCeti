/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Cones
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import Mathlib.CategoryTheory.WithTerminal.Basic
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Slice.StrictSegal

/-!
# Cones in a category as cones in its nerve

Let `G : A ⥤ C` be a functor. A cone `s` over `G` defines a cone in the nerve of `C` over the map of
nerves of `G`, a vertex `CategoryTheory.nerve.coneVertex s` of the slice, with the same cone point
and the same legs. Since the nerve is strict Segal, it is the only one with these legs
(`CategoryTheory.nerve.eq_coneVertex`).

For the construction regard `s` as a functor to `C` from the category `WithInitial A` obtained by
adjoining an initial object to `A`. Every diagram in the nerve of a category with an initial object
has a cone with this object as cone point.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.8 and §1.2.13.
-/

public section

universe v u

open CategoryTheory Limits Simplicial Opposite SSet

namespace CategoryTheory.nerve

variable {A C : Type u} [Category.{v} A] [Category.{v} C] {G : A ⥤ C}

/-- A cone over `G : A ⥤ C` as a functor on the category `A` with an initial object adjoined. -/
private def extend (s : Cone G) : WithInitial A ⥤ C :=
  WithInitial.lift G s.π.app fun _ _ f ↦ s.w f

private lemma exists_cone_incl (A : Type u) [Category.{v} A] :
    ∃ c : (slice (nerveMap (WithInitial.incl (C := A)))) _⦋0⦌,
      (slice.π _).app _ c = nerveEquiv.symm WithInitial.star :=
  ((isInitialVertex_iff _).2 ⟨WithInitial.starInitial⟩).exists_slice_π_app_eq _

private lemma nerveMap_incl_comp (s : Cone G) :
    𝟙 _ ≫ nerveMap WithInitial.incl ≫ nerveMap (extend s) = nerveMap G :=
  rfl

/-- The cone in the nerve of `C` given by a cone over a functor `G : A ⥤ C`. -/
noncomputable def coneVertex (s : Cone G) : (slice (nerveMap G)) _⦋0⦌ :=
  (slice.map (𝟙 _) (nerveMap (extend s)) (nerveMap_incl_comp s)).app _ (exists_cone_incl A).choose

/-- The cone point of the cone in the nerve given by `s` is the cone point of `s`. -/
-- Not `@[simp]`: `SSet.slice.π_app` rewrites the left-hand side.
lemma π_app_coneVertex (s : Cone G) :
    (slice.π (nerveMap G)).app _ (coneVertex s) = nerveEquiv.symm s.pt := by
  rw [coneVertex, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, slice.map_π,
    NatTrans.comp_app, ConcreteCategory.comp_apply, (exists_cone_incl A).choose_spec]
  exact (extend s).mapComposableArrows_obj_mk₀ _

private lemma edge_eq_of_isInitial {X Y : C} (hX : IsInitial X) {x y : (nerve C) _⦋0⦌}
    (e : (nerve C).Edge x y) (hx : x = nerveEquiv.symm X) (hy : y = nerveEquiv.symm Y) :
    e.edge = (edgeMk (hX.to Y)).edge := by
  subst hx hy
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  rw [hX.hom_ext f (hX.to Y)]

/-- The legs of the cone in the nerve given by `s` are the legs of `s`. -/
@[simp]
lemma leg_coneVertex_edge (s : Cone G) (a : A) :
    (slice.leg (coneVertex s) (nerveEquiv.symm a)).edge = (edgeMk (s.π.app a)).edge := by
  refine (slice.leg_map_edge _ _ _ _).trans ?_
  rw [Edge.map_edge, edge_eq_of_isInitial WithInitial.starInitial
    (slice.leg (exists_cone_incl A).choose (nerveEquiv.symm a)) (exists_cone_incl A).choose_spec
    (nerveMap_app_nerveEquiv_symm _ a)]
  exact (extend s).mapComposableArrows_obj_mk₁ _

/-- A cone in the nerve is determined by its cone point and its legs. -/
lemma eq_coneVertex (s : Cone G) (c : (slice (nerveMap G)) _⦋0⦌)
    (h : (slice.π _).app _ c = nerveEquiv.symm s.pt)
    (h' : ∀ a, (slice.leg c (nerveEquiv.symm a)).edge = (edgeMk (s.π.app a)).edge) :
    c = coneVertex s := by
  refine slice.ext_of_leg (h.trans (π_app_coneVertex s).symm) fun k ↦ ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
  rw [h', leg_coneVertex_edge]

end CategoryTheory.nerve
