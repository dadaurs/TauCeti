/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Discrete

/-!
# Terminal vertices and pullback squares as limit cones

Terminal vertices are the limit cones over the empty diagram, and pullback squares are the limit
cones over diagrams of shape `Λ[2, 2]`. We record both statements in terms of `SSet.IsLimitCone`, in
a form which describes the maps out of a simplicial set `K` that send a given vertex to a terminal
vertex or a given square to a pullback square. We also show that the shape `Λ[2, 2]` is a
quasicategory, being the join of two points with a point.

## Main definitions and results

* `SSet.pointCone x`: the vertex `x`, as a cone over the empty diagram.
* `SSet.isLimitCone_pointCone_comp_iff`: a map sends this cone to a limit cone exactly when it sends
  `x` to a terminal vertex.
* `SSet.isLimitCone_coneIso_hom_comp_iff`: pullback squares are limit cones.
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

universe w u

namespace SSet

variable {C K : SSet.{u}}

instance quasicategory_boundary_one : Quasicategory (∂Δ[1] : SSet.{u}) := by
  have h (n : ℕ) : Function.Surjective
      ((∂Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) := by
    rintro ⟨s, hs⟩
    -- A monotone map to `Fin 2` which is not surjective is constant.
    have hs' (i : Fin (n + 1)) : stdSimplex.asOrderHom s i = stdSimplex.asOrderHom s 0 := by
      by_contra hne
      refine hs fun j ↦ ?_
      by_cases hj : stdSimplex.asOrderHom s 0 = j
      · exact ⟨_, hj⟩
      · exact ⟨i, by omega⟩
    refine ⟨(∂Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op ⟨s, hs⟩, ?_⟩
    refine Subtype.ext (stdSimplex.objEquiv.injective ?_)
    ext i : 3
    exact (hs' i).symm
  have := isIso_constHomEquiv_symm (v := id) Function.bijective_id h
  exact quasicategory_of_iso (asIso ((constHomEquiv _).symm id)).symm

/-- The shape of cospans is a quasicategory: it is the join of two points with a point. -/
instance quasicategory_horn_two_two : Quasicategory (Λ[2, 2] : SSet.{u}) :=
  quasicategory_of_iso square.cospanIso.symm

/-- A square is a pullback square exactly when the corresponding cone `Δ[0] ⋆ Λ[2, 2] ⟶ C` is a
limit cone. -/
lemma isLimitCone_coneIso_hom_comp_iff (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsLimitCone (square.coneIso.hom ≫ σ) ↔ IsPullbackSquare σ := by
  rw [isPullbackSquare_iff, ← isLimitCone_iff, square.objEquiv_cone]

/-- The empty simplicial set, as a discrete simplicial set. -/
abbrev emptyShape : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

lemma not_nonempty_emptyShape : ¬ emptyShape.{u}.Nonempty := fun ⟨x⟩ ↦ x.elim

instance small_sigma_emptyShape : Small.{w} (Σ n : ℕ, emptyShape.{u} _⦋n⦌) :=
  have : IsEmpty (Σ n : ℕ, emptyShape.{u} _⦋n⦌) := ⟨fun x ↦ x.2.elim⟩
  inferInstance

/-- The cone over the empty diagram given by a vertex. -/
noncomputable def pointCone (x : K _⦋0⦌) : join Δ[0] emptyShape ⟶ K :=
  have := join.isIso_inl (K := Δ[0]) not_nonempty_emptyShape.{u}
  inv (join.inl Δ[0] emptyShape) ≫ const x

/-- A map sends the cone given by a vertex `x` to a limit cone exactly when it sends `x` to a
terminal vertex. -/
lemma isLimitCone_pointCone_comp_iff (x : K _⦋0⦌) (f : K ⟶ C) :
    IsLimitCone (pointCone x ≫ f) ↔ C.IsTerminalVertex (f.app _ x) := by
  have := join.isIso_inl (K := Δ[0]) not_nonempty_emptyShape.{u}
  rw [IsLimitCone, slice.isLimit_iff_isTerminalVertex_π _ not_nonempty_emptyShape, slice.π_app,
    Equiv.apply_symm_apply, pointCone]
  simp [yonedaEquiv_const]

end SSet
