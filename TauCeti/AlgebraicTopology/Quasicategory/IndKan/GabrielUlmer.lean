/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.Reconstruction
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FunctorEquivalence

/-!
# The inverse on functor quasicategories in Gabriel–Ulmer duality

The extension `indMap` acts on entire families of functors between compact parts.
Restricting to those preserving `κ`-small colimits yields an explicit inverse to
`restrictToCompact`. Its composite with restriction is strictly the identity on
all simplices of the functor quasicategory.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.7.10.
-/

public section

universe w u

open CategoryTheory MonoidalClosed SimplicialCategory Simplicial

namespace SSet.QCat

section Accessible

variable (κ : Cardinal.{w}) (C D : QCat.{u}) [IsCardinalAccessible C.obj κ]
  [IsCardinalAccessible D.obj κ]

/-- Coherent extension of arbitrary families of functors between compact parts. -/
noncomputable def indMapFunctor :
    (ihom (compactPart C κ).obj).obj (compactPart D κ).obj ⟶ (ihom C.obj).obj D.obj :=
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  (ihom _).map (compactPartι D κ).hom ≫
    IsCardinalAccessible.extendFromCompactObjects C.obj D.obj κ

/-- Extension restricts to the given family followed by the inclusion of compact objects. -/
@[reassoc (attr := simp)]
theorem indMapFunctor_pre :
    indMapFunctor κ C D ≫ (pre (compactPartι C κ).hom).app D.obj =
      (ihom _).map (compactPartι D κ).hom := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  rw [indMapFunctor, Category.assoc]
  exact (congrArg ((ihom (compactPart C κ).obj).map (compactPartι D κ).hom ≫ ·)
    (IsCardinalAccessible.extendFromCompactObjects_restrict C.obj D.obj κ)).trans
      (Category.comp_id _)

variable {C D κ}

/-- On vertices, coherent extension is `indMap`. -/
theorem indMapFunctor_app (x : ((ihom (compactPart C κ).obj).obj (compactPart D κ).obj) _⦋0⦌) :
    (homEquiv' C D).symm ((indMapFunctor κ C D).app _ x) =
      indMap ((homEquiv' _ _).symm x) := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  ext1
  rw [homEquiv'_symm_hom, indMapFunctor, NatTrans.comp_app_apply]
  rw [indMap_hom, homEquiv'_symm_hom]
  have h := IsCardinalAccessible.extendFromCompactObjects_app (C := C.obj) (κ := κ)
    (ihomObj₀Equiv _ _ x ≫ (compactPartι D κ).hom)
  rw [← ihomObj₀Equiv_ihom_map_app, Equiv.symm_apply_apply] at h
  rw [h, Equiv.apply_symm_apply, ihomObj₀Equiv_ihom_map_app]

end Accessible

variable (κ : Cardinal.{w}) (C D : QCat.{max w u}) [IsCardinalAccessible C.obj κ]
  [C.obj.HasCardinalSmallColimits κ] [IsCardinalAccessible D.obj κ]
  [D.obj.HasCardinalSmallColimits κ]

/-- Extension of families of functors preserving `κ`-small colimits to families preserving
small colimits and compact objects. -/
noncomputable def indMapColimitFunctor :
    (functorsOfProperty (preservesCardinalSmallColimits κ) (compactPart C κ)
      (compactPart D κ) : SSet) ⟶ functorsOfProperty (preservesColimitsAndCompactObjects κ) C D :=
  Subcomplex.lift ((functorsOfProperty _ _ _).ι ≫ indMapFunctor κ C D) (by
    refine (range_le_functorsOfProperty_iff _ _).2 fun x ↦ ?_
    rw [NatTrans.comp_app_apply, indMapFunctor_app]
    exact (preservesColimitsAndCompactObjects_iff _ _
      (compactPartι_indMap ((homEquiv' _ _).symm x.val)).symm).2
        ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property))

/-- Coherent extension on the indicated subcategories agrees with unrestricted extension. -/
@[reassoc (attr := simp)]
theorem indMapColimitFunctor_ι :
    indMapColimitFunctor κ C D ≫ (functorsOfProperty _ _ _).ι =
      (functorsOfProperty _ _ _).ι ≫ indMapFunctor κ C D := by
  rw [indMapColimitFunctor, Subcomplex.lift_ι]

/-- The Gabriel–Ulmer extension functor is a strict section of restriction. -/
@[reassoc (attr := simp)]
theorem indMapColimitFunctor_restrictToCompact :
    indMapColimitFunctor κ C D ≫ restrictToCompact κ C D = 𝟙 _ := by
  rw [← cancel_mono ((functorsOfProperty _ _ _).ι ≫ (ihom _).map (compactPartι D κ).hom),
    Category.assoc, restrictToCompact_ι, indMapColimitFunctor_ι_assoc, indMapFunctor_pre,
    Category.id_comp]

/-- Coherent extension gives the inverse categorical equivalence on functor
quasicategories in Gabriel–Ulmer duality. -/
theorem isCategoricalEquivalence_indMapColimitFunctor :
    IsCategoricalEquivalence
      (X := ⟨functorsOfProperty (preservesCardinalSmallColimits κ) (compactPart C κ)
        (compactPart D κ), inferInstance⟩)
      (Y := ⟨functorsOfProperty (preservesColimitsAndCompactObjects κ) C D, inferInstance⟩)
      (ObjectProperty.homMk (indMapColimitFunctor κ C D)) := by
  let X : QCat := ⟨functorsOfProperty (preservesCardinalSmallColimits κ)
    (compactPart C κ) (compactPart D κ), inferInstance⟩
  let Y : QCat := ⟨functorsOfProperty (preservesColimitsAndCompactObjects κ) C D, inferInstance⟩
  let F : X ⟶ Y := ObjectProperty.homMk (indMapColimitFunctor κ C D)
  let G : Y ⟶ X := ObjectProperty.homMk (restrictToCompact κ C D)
  have hG : IsCategoricalEquivalence G := .of_rlp_monomorphisms rlp_restrictToCompact
  have e : F ≫ G = 𝟙 X :=
    ObjectProperty.hom_ext _ (indMapColimitFunctor_restrictToCompact κ C D)
  exact hG.of_comp_right (f := F) (e.symm ▸ IsCategoricalEquivalence.id X)

/-- The space of coherent strict sections of Gabriel–Ulmer restriction is contractible. -/
theorem kanComplex_and_isWeaklyContractible_coherentSections_restrictToCompact :
    KanComplex (coherentSections (restrictToCompact κ C D) : SSet) ∧
      IsWeaklyContractible (coherentSections (restrictToCompact κ C D) : SSet) :=
  ihomOver.kanComplex_and_isWeaklyContractible_of_rlp_monomorphisms
    rlp_restrictToCompact (𝟙 _)

end SSet.QCat
