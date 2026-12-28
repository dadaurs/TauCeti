/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic

/-!
# Limit cones as an extension property

A cone `c : Δ[0] ⋆ L ⟶ C` is a limit cone if and only if every map `∂Δ[n + 1] ⋆ L ⟶ C` which
restricts to `c` at the last vertex extends to `Δ[n + 1] ⋆ L`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

variable {L C : SSet.{u}}

/-- The last vertex of the boundary of a simplex. -/
abbrev boundary.last (n : ℕ) : Δ[0] ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  const (boundary.vertex n (Fin.last (n + 1)))

/-- The property of a map `Δ[0] ⋆ L ⟶ C` to be a limit cone over its restriction to `L`. -/
def IsLimitCone (c : join Δ[0] L ⟶ C) : Prop :=
  slice.IsLimit (join.inr Δ[0] L ≫ c) (slice.objEquiv.symm ⟨c, rfl⟩)

lemma slice.isLimit_iff_isLimitCone {p : L ⟶ C} (c : (slice p) _⦋0⦌) :
    slice.IsLimit p c ↔ IsLimitCone (slice.objEquiv c).val :=
  slice.isLimit_iff_of_val_eq (by rw [Equiv.apply_symm_apply])

theorem isLimitCone_iff_exists_extension (c : join Δ[0] L ⟶ C) :
    IsLimitCone c ↔ ∀ (n : ℕ) (g : join (∂Δ[n + 1] : SSet) L ⟶ C),
      join.map (boundary.last n) (𝟙 L) ≫ g = c →
        ∃ G : join Δ[n + 1] L ⟶ C, join.map ∂Δ[n + 1].ι (𝟙 L) ≫ G = g := by
  rw [IsLimitCone, slice.isLimit_iff, isTerminalVertex_iff_last_vertex]
  constructor
  · intro H n g hg
    have hr : join.inr _ L ≫ g = join.inr Δ[0] L ≫ c := by
      rw [← hg, join.inr_map_assoc, Category.id_comp]
    obtain ⟨σ, hσ⟩ := H (slice.homEquiv.symm ⟨g, hr⟩) (by
      refine slice.objEquiv.injective (Subtype.ext ?_)
      rw [slice.homEquiv_symm_app_coe, Equiv.apply_symm_apply, yonedaEquiv_symm_zero]
      exact hg)
    refine ⟨(slice.homEquiv σ).val, ?_⟩
    rw [← slice.homEquiv_comp_coe, ← hσ, Equiv.apply_symm_apply]
  · intro H n σ₀ hσ₀
    obtain ⟨G, hG⟩ := H n (slice.homEquiv σ₀).val (by
      have h := slice.homEquiv_symm_app_coe (slice.homEquiv σ₀)
        (boundary.vertex n (Fin.last (n + 1)))
      rw [Equiv.symm_apply_apply, hσ₀, Equiv.apply_symm_apply, yonedaEquiv_symm_zero] at h
      exact h.symm)
    have hr : join.inr _ L ≫ G = join.inr Δ[0] L ≫ c := by
      rw [← (slice.homEquiv σ₀).property, ← hG, join.inr_map_assoc, Category.id_comp]
    refine ⟨slice.homEquiv.symm ⟨G, hr⟩, slice.homEquiv.injective (Subtype.ext ?_)⟩
    rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hG]

end SSet
