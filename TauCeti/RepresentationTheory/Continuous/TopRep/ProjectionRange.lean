/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Subquotients
public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# The diagram of projection ranges

Given a cone of topological representations, replace each object of the
diagram by the range of its projection with the subspace topology. All
transition maps become surjective, and a limit cone remains limiting.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits

universe w

variable {R G J : Type*} [Ring R] [TopologicalSpace R] [Monoid G] [Category* J]
  {X : J ⥤ TopRep.{w} R G} (s : Cone X)

namespace ProjectionRange

/-- The submodule of coordinates realized by points of the cone. -/
abbrev coord (j : J) : Submodule R (X.obj j).V :=
  LinearMap.range (s.π.app j).hom.toContinuousLinearMap.toLinearMap

theorem stable (j : J) (g : G) (x : X.obj j) (hx : x ∈ coord s j) :
    (X.obj j).ρ g x ∈ coord s j := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨s.pt.ρ g y, hom_comm_apply (s.π.app j) g y⟩

/-- The range with its induced action. -/
abbrev obj (j : J) := subrepresentation (X.obj j) (coord s j) (stable s j)

/-- The inclusion of the projection range. -/
abbrev incl (j : J) := subrepresentationι (X.obj j) (coord s j) (stable s j)

/-- The canonical projection with codomain restricted to its range. -/
abbrev proj (j : J) := subrepresentationLift (X.obj j) (coord s j) (stable s j)
  (s.π.app j) (fun x ↦ ⟨x, rfl⟩)

theorem proj_surjective (j : J) : Function.Surjective (proj s j).hom := by
  intro x
  obtain ⟨y, hy⟩ := x.property
  exact ⟨y, Subtype.ext ((congrArg Subtype.val (subrepresentationLift_apply _ _ _ _ _ y)).trans
    hy)⟩

instance (j : J) : Mono (incl s j) :=
  ⟨fun _ _ h ↦ hom_ext (DFunLike.ext _ _ fun x ↦ subrepresentationι_injective _ _ _
    (ConcreteCategory.congr_hom h x))⟩

@[reassoc (attr := simp)]
theorem proj_incl (j : J) : proj s j ≫ incl s j = s.π.app j :=
  subrepresentationLift_comp_ι ..

/-- A transition sends the range of its source projection onto the target range. -/
def map {i j : J} (u : i ⟶ j) : obj s i ⟶ obj s j :=
  subrepresentationLift _ _ (stable s j) (incl s i ≫ X.map u) fun x ↦ by
    obtain ⟨y, rfl⟩ := proj_surjective s i x
    refine ⟨y, ?_⟩
    have h : proj s i ≫ incl s i ≫ X.map u = s.π.app j := by
      rw [proj_incl_assoc, s.w]
    exact ConcreteCategory.congr_hom h.symm y

@[reassoc (attr := simp)]
theorem map_incl {i j : J} (u : i ⟶ j) : map s u ≫ incl s j = incl s i ≫ X.map u :=
  subrepresentationLift_comp_ι ..

@[reassoc (attr := simp)]
theorem proj_map {i j : J} (u : i ⟶ j) : proj s i ≫ map s u = proj s j := by
  rw [← cancel_mono (incl s j), Category.assoc, map_incl, proj_incl_assoc, s.w, proj_incl]

theorem map_surjective {i j : J} (u : i ⟶ j) : Function.Surjective (map s u).hom := by
  intro x
  obtain ⟨y, rfl⟩ := proj_surjective s j x
  exact ⟨(proj s i).hom y, ConcreteCategory.congr_hom (proj_map s u) y⟩

/-- The diagram of projection ranges with surjective transition maps. -/
abbrev diagram : J ⥤ TopRep.{w} R G where
  obj := obj s
  map u := map s u
  map_id j := by rw [← cancel_mono (incl s j), map_incl, X.map_id, Category.comp_id,
    Category.id_comp]
  map_comp u v := by
    rw [← cancel_mono (incl s _), Category.assoc, map_incl, map_incl, map_incl_assoc,
      X.map_comp]

/-- The inclusion into the original diagram. -/
def inclusion : diagram s ⟶ X where
  app j := incl s j
  naturality _ _ u := map_incl s u

/-- The cone with each projection restricted to its range. -/
abbrev cone : Cone (diagram s) where
  pt := s.pt
  π :=
    { app := proj s
      naturality := fun _ _ u ↦ by
        exact (Category.id_comp _).trans (proj_map s u).symm }

/-- Passing to projection ranges preserves the universal property of a limit. -/
def isLimit (hs : IsLimit s) : IsLimit (cone s) where
  lift t := hs.lift ((Cone.postcompose (inclusion s)).obj t)
  fac t j := by
    change hs.lift ((Cone.postcompose (inclusion s)).obj t) ≫ proj s j = t.π.app j
    rw [← cancel_mono (incl s j), Category.assoc, proj_incl, hs.fac]
    rfl
  uniq t m h := by
    apply hs.hom_ext
    intro j
    rw [hs.fac, ← proj_incl, ← Category.assoc]
    exact congrArg (· ≫ incl s j) (h j)

instance discrete (j : J) [DiscreteTopology (X.obj j).V] :
    DiscreteTopology (obj s j).V := inferInstanceAs (DiscreteTopology (coord s j))

theorem continuous_action [TopologicalSpace G] (j : J)
    (h : Continuous fun q : G × (X.obj j).V ↦ (X.obj j).ρ q.1 q.2) :
    Continuous fun q : G × (obj s j).V ↦ (obj s j).ρ q.1 q.2 := by
  have e : ∀ (g : G) (x : obj s j), (obj s j).ρ g x =
      ⟨(X.obj j).ρ g x.val, stable s j g x.val x.property⟩ :=
    subrepresentation_ρ_apply _ _ _
  simp only [e]
  exact (h.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

end ProjectionRange

end TopRep
