/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Preservation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes

/-!
# Colimit cocones and equivalences

Equivalent cocones in a quasicategory are colimit cocones together, and the cone points of two
colimit cocones of the same diagram are equivalent.

## Main results

* `SSet.isColimitCocone_iff_of_isEquivalence`: invariance under equivalences in the quasicategory
  of maps `K ⋆ Δ[0] ⟶ Y`.
* `SSet.IsColimitCocone.nonempty_iso`: uniqueness of the cone point.

## References

* J. Lurie, *Higher Topos Theory*, §§1.2.13, 4.2.4.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {K Y : SSet.{u}} [Quasicategory Y]

/-- Pointwise equivalent maps `K ⋆ Δ[0] ⟶ Y` are colimit cocones together. -/
lemma isColimitCocone_iff_of_homotopy {φ ψ : join K Δ[0] ⟶ Y}
    (H : Homotopy φ ψ) (h : ∀ k, (H.component k).IsEquivalence) :
    IsColimitCocone φ ↔ IsColimitCocone ψ := by
  have := coslice.isColimit_map_iff_of_pointwiseEquivalence H h (p := join.inl K Δ[0]) rfl rfl
    (coslice.objEquiv.symm ⟨𝟙 _, Category.comp_id _⟩)
  rwa [← isColimitCocone_comp_iff, ← isColimitCocone_comp_iff, Equiv.apply_symm_apply,
    Category.id_comp, Category.id_comp] at this

/-- Equivalent maps `K ⋆ Δ[0] ⟶ Y` are colimit cocones together. -/
theorem isColimitCocone_iff_of_isEquivalence {φ ψ : join K Δ[0] ⟶ Y}
    {a : Edge ((ihomObj₀Equiv _ _).symm φ) ((ihomObj₀Equiv _ _).symm ψ)} (ha : a.IsEquivalence) :
    IsColimitCocone φ ↔ IsColimitCocone ψ :=
  isColimitCocone_iff_of_homotopy (ihomEdgeEquiv _ _ a) fun k ↦ by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Equiv.symm_apply_apply]
    exact (Edge.isEquivalence_ofEq_iff _ _).2 (ha.map _)

omit [Quasicategory Y] in
/-- The cone points of two colimit cocones of the same diagram are equivalent. -/
theorem IsColimitCocone.nonempty_iso {φ ψ : join K Δ[0] ⟶ Y} (hφ : IsColimitCocone φ)
    (hψ : IsColimitCocone ψ) (h : join.inl _ _ ≫ φ = join.inl _ _ ≫ ψ) :
    Nonempty (mk (yonedaEquiv (join.inr _ _ ≫ φ)) ≅ mk (yonedaEquiv (join.inr _ _ ≫ ψ))) := by
  let a : (coslice (join.inl _ _ ≫ ψ)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, h⟩
  let b : (coslice (join.inl _ _ ≫ ψ)) _⦋0⦌ := coslice.objEquiv.symm ⟨ψ, rfl⟩
  have ha : coslice.IsColimit _ a := by
    rw [← isColimitCocone_iff, Equiv.apply_symm_apply]
    exact hφ
  have hb : coslice.IsColimit _ b := by
    rw [← isColimitCocone_iff, Equiv.apply_symm_apply]
    exact hψ
  have i := ((coslice.isColimit_iff _).1 ha).isInitialMk.uniqueUpToIso
    ((coslice.isColimit_iff _).1 hb).isInitialMk
  have i' : mk ((coslice.π _).app _ a) ≅ mk ((coslice.π _).app _ b) :=
    (mapHomotopyCategory (coslice.π _)).mapIso i
  rw [coslice.π_app, coslice.π_app, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at i'
  exact ⟨i'⟩

end SSet
