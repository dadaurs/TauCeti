/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# The functor to the homotopy category given by a map out of a nerve

A map `Φ : N(C) ⟶ D` from the nerve of a category to a simplicial set induces a functor
`C ⥤ ho D`. When `D` is a quasicategory, this functor sends `f` to an isomorphism exactly when `Φ`
sends `f` to an equivalence, so the morphisms inverted by `Φ` have the closure properties of
isomorphisms.

## Main definitions

* `SSet.nerveHoFunctor Φ`: the functor `C ⥤ ho D`.
* `SSet.nerveInverted Φ`: the morphisms of `C` that `Φ` sends to equivalences.
-/

public section

open CategoryTheory Simplicial

universe v u

namespace SSet

variable {C : Type u} [Category.{v} C] {D : SSet.{max u v}} (Φ : nerve C ⟶ D)

/-- The functor to the homotopy category given by a map out of the nerve of a category. -/
@[expose]
noncomputable def nerveHoFunctor : C ⥤ D.HomotopyCategory where
  obj x := .mk (Φ.app _ (nerveEquiv.symm x))
  map f := HomotopyCategory.homMk ((nerve.edgeMk f).map Φ)
  map_id x := (congrArg (fun e ↦ HomotopyCategory.homMk (Edge.map e Φ)) (nerve.edgeMk_id x)).trans
    ((congrArg HomotopyCategory.homMk (Edge.map_id _ _)).trans (HomotopyCategory.homMk_id _))
  map_comp f g := (HomotopyCategory.homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff f g _).2 rfl).some.map Φ)).symm

/-- The morphisms that are sent to equivalences by a map out of the nerve of a category. -/
@[expose]
def nerveInverted : MorphismProperty C :=
  fun _ _ f ↦ ((nerve.edgeMk f).map Φ).IsEquivalence

variable [Quasicategory D]

lemma isIso_nerveHoFunctor_map_iff {x y : C} (f : x ⟶ y) :
    IsIso ((nerveHoFunctor Φ).map f) ↔ nerveInverted Φ f :=
  (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).symm

lemma nerveInverted_eq : nerveInverted Φ =
    (MorphismProperty.isomorphisms _).inverseImage (nerveHoFunctor Φ) := by
  ext _ _ f
  exact (isIso_nerveHoFunctor_map_iff Φ f).symm

instance : (nerveInverted Φ).HasTwoOutOfThreeProperty := by
  rw [nerveInverted_eq]
  infer_instance

instance : (nerveInverted Φ).ContainsIdentities := by
  rw [nerveInverted_eq]
  infer_instance

instance : (nerveInverted Φ).RespectsIso := by
  rw [nerveInverted_eq]
  infer_instance

instance : (nerveInverted Φ).IsStableUnderRetracts := by
  rw [nerveInverted_eq]
  infer_instance

end SSet
