/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Isom

/-!
# Limit cones as diagrams

A cone over a diagram `J ⟶ C` is the same as a diagram `G : Δ[0] ⋆ J ⟶ C`. We say that `G` is a
limit cone (`SSet.IsLimitCone`) if it is a limit cone over its restriction to `J`. In a
quasicategory `C` this property is invariant under equivalences in `Fun(Δ[0] ⋆ J, C)`
(`SSet.isLimitCone_iff_of_isEquivalence`).
-/

public section

open CategoryTheory MonoidalClosed MorphismProperty Opposite Simplicial

universe u

namespace SSet

variable {C D J J' K : SSet.{u}}

/-- A diagram `Δ[0] ⋆ J ⟶ C` is a *limit cone* if it is a limit cone over its restriction to
`J`. -/
@[expose] def IsLimitCone (G : join Δ[0] J ⟶ C) : Prop :=
  slice.IsLimit (join.inr _ _ ≫ G) (slice.objEquiv.symm ⟨G, rfl⟩)

/-- A vertex of the slice is a limit cone exactly when the corresponding diagram is one. -/
lemma isLimitCone_iff {q : J ⟶ C} (c : (slice q) _⦋0⦌) :
    IsLimitCone (slice.objEquiv c).val ↔ slice.IsLimit q c :=
  slice.isLimit_iff_of_val_eq (by rw [Equiv.apply_symm_apply])

/-- Limit cones are preserved and reflected by trivial fibrations. -/
lemma isLimitCone_comp_iff_of_rlp (G : join Δ[0] J ⟶ C) {f : C ⟶ D}
    (hf : (monomorphisms SSet.{u}).rlp f) : IsLimitCone (G ≫ f) ↔ IsLimitCone G := by
  unfold IsLimitCone
  rw [← slice.isLimit_map_iff_of_rlp hf (Category.id_comp _)]
  refine slice.isLimit_iff_of_val_eq ?_
  rw [slice.objEquiv_map_app_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply, join.map_id,
    Category.id_comp]

/-- Limit cones are invariant under equivalences of diagrams. -/
theorem isLimitCone_iff_of_isEquivalence [Quasicategory C]
    {G G' : ((ihom (join Δ[0] J)).obj C) _⦋0⦌} (e : Edge G G') (he : e.IsEquivalence) :
    IsLimitCone (ihomObj₀Equiv _ C G) ↔ IsLimitCone (ihomObj₀Equiv _ C G') := by
  obtain ⟨H, h₀, h₁⟩ := exists_isom_factorization_of_isEquivalence e he
  rw [h₀, h₁, isLimitCone_comp_iff_of_rlp _ (isom.rlp_evalAt 0),
    isLimitCone_comp_iff_of_rlp _ (isom.rlp_evalAt 1)]

/-- Equivalent cones in a quasicategory `K` are sent to limit cones by the same maps out of `K`. -/
theorem isLimitCone_comp_iff_of_isEquivalence [Quasicategory K] [Quasicategory C]
    {G G' : join Δ[0] J ⟶ K} (e : Edge ((ihomObj₀Equiv _ K).symm G) ((ihomObj₀Equiv _ K).symm G'))
    (he : e.IsEquivalence) (f : K ⟶ C) : IsLimitCone (G ≫ f) ↔ IsLimitCone (G' ≫ f) := by
  simpa only [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply] using
    isLimitCone_iff_of_isEquivalence (e.map ((ihom (join Δ[0] J)).map f)) (he.map _)

/-- Limit cones are invariant under isomorphisms of shapes. -/
lemma isLimitCone_map_comp_iff (i : J' ≅ J) (G : join Δ[0] J ⟶ C) :
    IsLimitCone (join.map (𝟙 _) i.hom ≫ G) ↔ IsLimitCone G := by
  unfold IsLimitCone
  rw [← slice.isLimit_map_iff_of_isIso (q := join.inr Δ[0] J' ≫ join.map (𝟙 _) i.hom ≫ G)
    i.hom (𝟙 C) (by simp) (slice.objEquiv.symm ⟨G, rfl⟩)]
  refine slice.isLimit_iff_of_val_eq ?_
  rw [slice.objEquiv_map_app_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id]

/-- A map `f : K ⟶ C` preserves the cones in `W` exactly when its composites with the diagrams
`Δ[0] ⋆ J ⟶ K` given by the cones in `W` are limit cones. -/
lemma preservesCones_iff_isLimitCone {W : ConeClass K} {f : K ⟶ C} : PreservesCones W f ↔
    ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ K), ∀ e ∈ W q, IsLimitCone ((slice.objEquiv e).val ≫ f) := by
  rw [preservesCones_iff]
  refine forall₂_congr fun J q ↦ forall₂_congr fun e _ ↦ slice.isLimit_iff_of_val_eq ?_
  rw [slice.objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp]

end SSet
