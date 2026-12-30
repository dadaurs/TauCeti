/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Maps to the simplicial set of maps out of two points

A map to `Fun(∂Δ[1], Y)` is the same as a pair of maps to `Y`, given by evaluation at the two
vertices.

## Main results

* `SSet.ihom_boundary_one_hom_ext`, `SSet.exists_ihom_boundary_one`: uniqueness and existence.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {Y Z : SSet.{u}}

/-- The faces of a map out of `∂Δ[1]` are its values at the vertices. -/
private lemma yonedaEquiv_ι_comp (g : (∂Δ[1] : SSet.{u}) ⟶ Z) (j : Fin 2) :
    yonedaEquiv (boundary.ι (n := 0) j ≫ g) = g.app _ (boundary.vertex 0 (j.succAbove 0)) := by
  rw [yonedaEquiv_comp, ← boundary.map_const_yonedaEquiv_ι]
  congr 1
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
  rw [this, op_id]
  exact (congrArg (fun k : (∂Δ[1] : SSet.{u}) _⦋0⦌ ⟶ _ ↦ (ConcreteCategory.hom k) _)
    ((∂Δ[1] : SSet.{u}).map_id _)).symm

/-- Maps to `Fun(∂Δ[1], Y)` agree when they agree after evaluation at both vertices. -/
lemma ihom_boundary_one_hom_ext {a b : Z ⟶ (ihom (∂Δ[1] : SSet.{u})).obj Y}
    (h : ∀ i, a ≫ evalAt (boundary.vertex 0 i) Y = b ≫ evalAt (boundary.vertex 0 i) Y) :
    a = b := by
  apply (ihomSwapEquiv _ _ _).injective
  refine boundary.hom_ext fun j ↦ yonedaEquiv.injective ?_
  rw [yonedaEquiv_ι_comp, yonedaEquiv_ι_comp]
  apply (ihomObj₀Equiv _ _).injective
  rw [ihomObj₀Equiv_ihomSwapEquiv_app, ihomObj₀Equiv_ihomSwapEquiv_app, h]

/-- Two maps to `Y` define a map to `Fun(∂Δ[1], Y)`. -/
lemma exists_ihom_boundary_one (a b : Z ⟶ Y) : ∃ e : Z ⟶ (ihom (∂Δ[1] : SSet.{u})).obj Y,
    e ≫ evalAt (boundary.vertex 0 0) Y = a ∧ e ≫ evalAt (boundary.vertex 0 1) Y = b := by
  refine ⟨(ihomSwapEquiv _ _ _).symm
    (boundary.descOne ((ihomObj₀Equiv _ Y).symm a) ((ihomObj₀Equiv _ Y).symm b)), ?_, ?_⟩
  · have h := yonedaEquiv_ι_comp (boundary.descOne ((ihomObj₀Equiv _ Y).symm a)
      ((ihomObj₀Equiv _ Y).symm b)) 1
    rw [boundary.ι_one_comp_descOne, Equiv.apply_symm_apply] at h
    rw [← ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply]
    exact ((Equiv.symm_apply_eq _).1 h).symm
  · have h := yonedaEquiv_ι_comp (boundary.descOne ((ihomObj₀Equiv _ Y).symm a)
      ((ihomObj₀Equiv _ Y).symm b)) 0
    rw [boundary.ι_zero_comp_descOne, Equiv.apply_symm_apply] at h
    rw [← ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply]
    exact ((Equiv.symm_apply_eq _).1 h).symm

end SSet
