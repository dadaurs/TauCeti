/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IndKan.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.FullInclusion

/-!
# Functors between accessible quasicategories that preserve compact objects

The restriction theorem for accessible quasicategories has a variant that also controls
compact objects. It identifies the functors preserving both `κ`-filtered colimits and
`κ`-compact objects with all functors between the compact parts. Neither quasicategory
needs to have `κ`-small colimits.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.3.5.11.
-/

public section

universe w u

open CategoryTheory Limits MonoidalClosed SimplicialCategory Simplicial MorphismProperty

namespace SSet.QCat

variable (κ : Cardinal.{w})

/-- Functors preserving both `κ`-filtered colimits and `κ`-compact objects. -/
@[expose] def preservesFilteredColimitsAndCompactObjects : FunctorProperty.{u} :=
  fun _ _ F ↦ PreservesCardinalFilteredColimits F.hom κ ∧ PreservesCompactObjects F κ

instance : IsMultiplicative (preservesFilteredColimitsAndCompactObjects.{w, u} κ) where
  id_mem _ := ⟨PreservesCardinalFilteredColimits.id, fun _ h ↦ h⟩
  comp_mem F G hF hG := by
    have := hF.1
    have := hG.1
    exact ⟨PreservesCardinalFilteredColimits.comp F.hom G.hom, fun x h ↦ hG.2 _ (hF.2 x h)⟩

variable (C D : QCat.{u})

/-- The full subcategory of the functor quasicategory on the functors preserving
`κ`-filtered colimits and `κ`-compact objects. -/
abbrev compactAccessibleFunctors :=
  functorsOfProperty (preservesFilteredColimitsAndCompactObjects κ) C D

theorem compactAccessibleFunctors_le :
    compactAccessibleFunctors κ C D ≤ cardinalFilteredColimitFunctors C.obj D.obj κ := by
  rw [cardinalFilteredColimitFunctors_def, le_fullEnhancedSubcategory_iff]
  intro F hF
  rw [← homEquiv'_symm_hom]
  exact ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hF).1

/-- Restrict functors that preserve filtered colimits and compact objects to the compact parts. -/
noncomputable def restrictAccessible :
    (compactAccessibleFunctors κ C D : SSet) ⟶
      (ihom (compactPart C κ).obj).obj (compactPart D κ).obj :=
  liftToCompact ((compactAccessibleFunctors κ C D).ι ≫ (pre (compactPartι C κ).hom).app _)
    fun F x ↦ by
      have h := ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 F.property).2 x.val
        ((mem_compactObjects_obj_zero_iff _).1 x.property)
      rw [homEquiv'_symm_hom] at h
      rw [NatTrans.comp_app_apply,
        ← (ihomObj₀Equiv _ _).symm_apply_apply (Subfunctor.ι _ |>.app _ F),
        pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
      exact h

@[reassoc (attr := simp)]
lemma restrictAccessible_map_ι :
    restrictAccessible κ C D ≫ (ihom _).map (compactPartι D κ).hom =
      (compactAccessibleFunctors κ C D).ι ≫ (pre (compactPartι C κ).hom).app _ := by
  rw [restrictAccessible, liftToCompact_map_ι]

variable {C D κ} in
/-- A functor that factors through compact objects on restriction preserves compact objects. -/
theorem preservesCompactObjects_of_compactPartι {F : C ⟶ D}
    {f : compactPart C κ ⟶ compactPart D κ} (e : f ≫ compactPartι D κ = compactPartι C κ ≫ F) :
    PreservesCompactObjects F κ := by
  intro x hx
  let y : (compactPart C κ).obj _⦋0⦌ := ⟨x, (mem_compactObjects_obj_zero_iff _).2 hx⟩
  have h : (f.hom.app _ y).val = F.hom.app _ x := congr($(e).hom.app _ y)
  rw [← h]
  exact (mem_compactObjects_obj_zero_iff _).1 (f.hom.app _ y).property

/-- Restriction on functors preserving compact objects is a base change of ordinary
restriction along the fully faithful inclusion of diagrams valued in compact objects. -/
theorem isPullback_restrictAccessible :
    IsPullback (Subcomplex.homOfLE (compactAccessibleFunctors_le κ C D))
      (restrictAccessible κ C D) (restrictCompactObjects C.obj D.obj κ)
      ((ihom _).map (compactPartι D κ).hom) := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift
    (s.fst ≫ (cardinalFilteredColimitFunctors C.obj D.obj κ).ι) ?_) ?_ ?_ ?_⟩⟩
  · rw [restrictAccessible_map_ι, restrictCompactObjects_def, Subcomplex.homOfLE_ι_assoc]
    rfl
  · refine (range_le_functorsOfProperty_iff _ _).2 fun x ↦ ⟨?_, ?_⟩
    · rw [homEquiv'_symm_hom, ← mem_cardinalFilteredColimitFunctors_iff, Equiv.symm_apply_apply]
      exact (s.fst.app _ x).property
    · apply preservesCompactObjects_of_compactPartι
      refine homEquiv'_symm_comp_compactPartι (G := s.snd) ?_ x
      rw [← s.condition, Category.assoc]
      exact congrArg (s.fst ≫ ·) (restrictCompactObjects_def _ _ _)
  · intro s
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.homOfLE_ι,
      Subcomplex.lift_ι]
  · intro s
    rw [← cancel_mono ((ihom _).map (compactPartι D κ).hom), Category.assoc,
      restrictAccessible_map_ι, Subcomplex.lift_ι_assoc, ← s.condition,
      Category.assoc]
    exact congrArg (s.fst ≫ ·) (restrictCompactObjects_def _ _ _).symm
  · intro s m h _
    rw [← cancel_mono (Subcomplex.ι _), Subcomplex.lift_ι, ← h, Category.assoc,
      Subcomplex.homOfLE_ι]

/-- Restriction is a trivial fibration as soon as the source is accessible and
the target admits `κ`-filtered colimits. -/
theorem rlp_restrictAccessible [IsCardinalAccessible C.obj κ]
    [HasCardinalFilteredColimits D.obj κ] :
    (monomorphisms SSet).rlp (restrictAccessible κ C D) :=
  MorphismProperty.of_isPullback (isPullback_restrictAccessible κ C D)
    (IsCardinalAccessible.rlp_restrictCompactObjects _ _ _)

instance isFullyFaithful_map_compactPartι (A : SSet.{u}) :
    IsFullyFaithful ((ihom A).map (compactPartι D κ).hom) := by
  change IsFullyFaithful ((ihom A).map (D.obj.compactObjects κ).ι)
  rw [compactObjects_eq]
  infer_instance

end SSet.QCat
