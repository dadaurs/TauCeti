/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.SquareCone
import TauCeti.AlgebraicTopology.Quasicategory.Limit.OppositeCone

/-!
# Limits of pullback squares

Limits of pullback squares are pullback squares. We state this for a family of squares in a
quasicategory `C` that is parametrized by a simplicial set `K`, that is, for a map
`Θ : (Δ[1] × Δ[1]) × K ⟶ C`, and for a cone in `K` which `Θ` sends to a limit cone for every vertex
of the square.

## Main result

* `SSet.isPullbackSquare_of_isLimitCone`: limits of pullback squares.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.5.2.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {C J K : SSet.{u}}

/-- **Limits of pullback squares are pullback squares.** Let `Θ` be a family of squares in `C`
parametrized by `K`, and let `e` be a cone in `K` that is sent to a limit cone by the value of `Θ`
at every vertex of the square. If `Θ` takes the vertices of the diagram of `e` to pullback squares,
then it takes the cone point of `e` to a pullback square. -/
theorem isPullbackSquare_of_isLimitCone [Quasicategory C] (Θ : (Δ[1] ⊗ Δ[1]) ⊗ K ⟶ C) {q : J ⟶ K}
    (e : (slice q) _⦋0⦌)
    (h₁ : ∀ x, IsLimitCone ((slice.objEquiv e).val ≫ lift (const x) (𝟙 K) ≫ Θ))
    (h₂ : ∀ j, IsPullbackSquare (lift (𝟙 (Δ[1] ⊗ Δ[1])) (const (q.app _ j)) ≫ Θ)) :
    IsPullbackSquare (lift (𝟙 (Δ[1] ⊗ Δ[1])) (const ((slice.π q).app _ e)) ≫ Θ) := by
  have hv (k : K _⦋0⦌) : ihomObj₀Equiv _ C ((curry Θ).app _ k) = lift (𝟙 _) (const k) ≫ Θ := by
    rw [ihomObj₀Equiv_app, uncurry_curry]
  let c := (slice.map (𝟙 J) (curry Θ) (Category.id_comp _)).app _ e
  have hπ : (slice.π _).app _ c = (curry Θ).app _ ((slice.π q).app _ e) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, slice.map_π, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
  let d : (slice (join.inr Δ[0] Λ[2, 2] ≫ square.coneIso.hom)) _⦋0⦌ :=
    slice.objEquiv.symm ⟨square.coneIso.hom, rfl⟩
  have hd {τ : Δ[1] ⊗ Δ[1] ⟶ C} : IsPullbackSquare τ ↔ slice.IsLimit _
      ((slice.map (𝟙 _) τ (Category.id_comp _)).app _ d) := by
    rw [← isLimitCone_coneIso_hom_comp_iff, ← isLimitCone_iff, slice.objEquiv_map_app_coe,
      Equiv.apply_symm_apply, join.map_id, Category.id_comp]
  rw [← hv, ← hπ, hd]
  refine slice.isLimit_map_of_forall_isLimit c (fun x ↦ ?_) d (fun j ↦ ?_) _
  · refine (isLimitCone_iff _).1 ?_
    rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, join.map_id, Category.id_comp,
      Category.id_comp, Category.assoc, curry_evalAt]
    exact h₁ x
  · rw [← hd, NatTrans.comp_app_apply, hv]
    exact h₂ j

end SSet
