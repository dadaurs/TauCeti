/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# The values of vertices of function complexes

A vertex of the simplicial set of maps `Fun(K, X)` given by a map `g : K ⟶ X` has, on each simplex,
the value of `g`.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalClosed

/-- The value of the vertex of a function complex given by a map. -/
lemma SSet.ihomObj₀Equiv_symm_app {K X : SSet.{u}} (g : K ⟶ X) {c : SimplexCategoryᵒᵖ}
    (a : op ⦋0⦌ ⟶ c) (v : K.obj c) :
    (show Functor.HomObj _ _ _ from (ihomObj₀Equiv K X).symm g).app c a v = g.app c v := by
  obtain ⟨x, rfl⟩ := (ihomObj₀Equiv K X).surjective g
  rw [Equiv.symm_apply_apply, ihomObj₀Equiv_apply]
  exact congrArg (fun p : op ⦋0⦌ ⟶ c ↦ (show Functor.HomObj _ _ _ from x).app c p v)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
