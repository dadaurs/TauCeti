/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.LocalEquivalence
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Monoid

/-!
# Idempotence and the mapping property of a reflective localization

The unit induces a homotopy equivalence on maps into every local object.
The two insertions of the unit into the localization endofunctor give the
same inverse of multiplication in the homotopy bicategory.
-/

public section

open CategoryTheory SSet Simplicial

universe u

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

/-- In a coreflection, restricting the coreflector to the full subcategory
is naturally equivalent to the identity. -/
noncomputable def coreflectorIso [SSet.IsFullyFaithful F.hom] : F ≫ G ≅ 𝟙 C := by
  have := adj.isFullyFaithful_left_iff_isIso_unit.mp inferInstance
  exact (asIso adj.unit).symm

variable {W : Set (C.obj _⦋1⦌)} (h : IsLocalization F.hom W)

include h adj in
theorem isIso_localization_monadMul : IsIso adj.monadMul := by
  have := adj.isFullyFaithful_right_iff_isIso_counit.mp
    (adj.isFullyFaithful_right_of_isLocalization h)
  exact adj.isIso_monadMul

/-- The endofunctor associated to a reflective localization is idempotent. -/
noncomputable def localizationIdempotent : (F ≫ G) ≫ F ≫ G ≅ F ≫ G :=
  @asIso _ _ _ _ _ (adj.isIso_localization_monadMul h)

include h adj

theorem localizationIdempotent_inv :
    (adj.localizationIdempotent h).inv = (λ_ (F ≫ G)).inv ≫ adj.unit ▷ (F ≫ G) ∧
    (adj.localizationIdempotent h).inv = (ρ_ (F ≫ G)).inv ≫ (F ≫ G) ◁ adj.unit := by
  have := adj.isIso_localization_monadMul h
  rw [adj.unit_whisker_eq, and_self, ← cancel_mono (adj.localizationIdempotent h).hom,
    Iso.inv_hom_id, Category.assoc]
  exact (congrArg (_ ≫ ·) adj.monadMul_unit |>.trans (Iso.inv_hom_id _)).symm

/-- Precomposing with a representative of the unit is a weak equivalence
of mapping spaces into a local object. -/
theorem localization_mapEquiv (x : C.obj _⦋0⦌)
    (η : Edge x (G.hom.app _ (F.hom.app _ x)))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x) = HomotopyCategory.homMk η)
    {z : C.obj _⦋0⦌} (hz : IsLocalObject W z) :
    IsWeakHomotopyEquivalence (rightMappingSpace.precomp z η) := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  exact (h.isLocalObject_iff z).1 hz η (adj.unit_mem_invertedEdges x η hη)

/-- A single unit homotopy works simultaneously for every source and local
target. The maps admit simplicial homotopy inverses. -/
theorem exists_localization_unit_homotopy_inverse :
    ∃ H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom),
      ∀ x z, IsLocalObject W z →
        let p := rightMappingSpace.precomp z (H.component x)
        ∃ i, Nonempty (Homotopy (p ≫ i) (𝟙 _)) ∧ Nonempty (Homotopy (i ≫ p) (𝟙 _)) := by
  have := adj.isFullyFaithful_right_of_isLocalization h
  obtain ⟨η, hη, -⟩ := adj.exists_isLocalization_unit
  exact ⟨η, fun x z hz ↦ (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).mp
    ((h.isLocalObject_iff z).mp hz (η.component x) (hη ⟨x, rfl⟩))⟩

end CategoryTheory.Bicategory.Adjunction
