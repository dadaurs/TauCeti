/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Fiber
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Restriction of right Kan extensions along embeddings with full image

The inclusion of a poset into its cartesianization shape, also after taking a product with
a parameter quasicategory, is a monomorphism with full image. To apply the universal property
of right Kan extensions to this map we transport the restriction arrow through the isomorphism
from the domain onto the image. The indexing comma simplicial sets and their tautological
cones are compatible with this transport.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.2.15.
* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, Remark 5.22.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalClosed Simplicial

namespace SSet

variable {A A' B C : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B}

/-- Changing the domain by an isomorphism leaves the pointwise limit condition unchanged. -/
theorem comma.isLimit_pointwiseCone_iff_of_isIso (a : A' ⟶ A) [IsIso a] (h : a ≫ i = i')
    (b : B _⦋0⦌) (G : B ⟶ C) :
    slice.IsLimit _ (pointwiseCone i' b G rfl) ↔ slice.IsLimit _ (pointwiseCone i b G rfl) := by
  have : IsIso (map a h (b := b)) := (isPullback_map a h).isIso_snd_of_isIso
  have e : map a h (b := b) ≫ (π i b ≫ i ≫ G) ≫ 𝟙 C = π i' b ≫ i' ≫ G := by
    rw [Category.comp_id, map_π_assoc, reassoc_of% h]
  rw [← slice.isLimit_map_iff_of_isIso _ _ e (pointwiseCone i b G rfl)]
  refine iff_of_eq (congrArg (slice.IsLimit _) ?_)
  apply slice.objEquiv.injective
  refine Subtype.ext ?_
  rw [slice.objEquiv_map_app_coe, objEquiv_pointwiseCone_coe, objEquiv_pointwiseCone_coe,
    Category.comp_id, map_coneMap_assoc]

/-- Right Kan extensions depend only on the embedding up to isomorphism over `B`. -/
theorem rightKanExtensions_eq_of_isIso (C : SSet.{u}) (a : A' ⟶ A) [IsIso a]
    (h : a ≫ i = i') : rightKanExtensions C i' = rightKanExtensions C i := by
  ext n x
  simp only [mem_rightKanExtensions_obj_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun b ↦
    comma.isLimit_pointwiseCone_iff_of_isIso a h b _

/-- Precomposition by an isomorphism identifies the subcategories of extendable diagrams. -/
theorem rightKanExtendable_preimage_pre_of_isIso (C : SSet.{u}) (a : A' ⟶ A) [IsIso a]
    (h : a ≫ i = i') :
    (rightKanExtendable C i').preimage ((pre a).app C) = rightKanExtendable C i := by
  rw [rightKanExtendable_def, preimage_fullEnhancedSubcategory, rightKanExtendable_def]
  congr 1
  funext x
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv A C).symm.surjective x
  rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply propext
  refine forall_congr' fun b ↦ ?_
  have : IsIso (comma.map a h (b := b)) := (comma.isPullback_map a h).isIso_snd_of_isIso
  exact slice.exists_isLimit_iff_of_isIso (comma.map a h) (𝟙 C) (by simp)

/-- Changing the source by an isomorphism over `B` identifies the two restriction arrows. -/
noncomputable def rightKanExtensions.restrictionIsoOfIsIso (C : SSet.{u})
    (a : A' ⟶ A) [IsIso a] (h : a ≫ i = i') :
    CategoryTheory.Arrow.mk (restriction C i') ≅ CategoryTheory.Arrow.mk (restriction C i) :=
  Arrow.isoMk (Subcomplex.eqToIso (rightKanExtensions_eq_of_isIso C a h))
    (Subcomplex.isoOfPreimageEq (asIso ((pre a).app C)).symm
      (rightKanExtendable_preimage_pre_of_isIso C a h)) (by
        dsimp only [CategoryTheory.Arrow.mk_hom]
        rw [← cancel_mono (rightKanExtendable C i).ι, Category.assoc, Category.assoc,
          restriction_ι, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι_assoc,
          Subcomplex.isoOfPreimageEq_hom_ι, Iso.symm_hom, asIso_inv, ← Category.assoc,
          restriction_ι, ← cancel_mono ((pre a).app C), Category.assoc, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id, ← NatTrans.comp_app, ← pre_map, h])

/-- Postcomposing by a monomorphism preserves the fiber over the image of a vertex. -/
theorem fiber_comp_of_mono (f : A ⟶ B) (g : B ⟶ C) [Mono g] (b : B _⦋0⦌) :
    fiber (f ≫ g) (g.app _ b) = fiber f b := by
  ext n x
  rw [mem_fiber_iff, mem_fiber_iff, NatTrans.comp_app_apply, ← NatTrans.naturality_apply]
  exact (injective_of_mono (g.app n)).eq_iff

namespace rightKanExtensions

open modelCategoryQuillen

variable [Quasicategory B] [Quasicategory C] [Mono i] {P : B _⦋0⦌ → Prop}

/-- The restriction of right Kan extensions along a monomorphism with full image to extendable
diagrams is a trivial fibration. -/
theorem rlp_restriction_of_range_eq_fullEnhancedSubcategory (C : SSet.{u}) [Quasicategory C]
    (hi : Subcomplex.range i = B.fullEnhancedSubcategory P) :
    (monomorphisms SSet.{u}).rlp (restriction C i) := by
  have e : Subcomplex.range i = Subcomplex.range (B.fullEnhancedSubcategory P).ι := by
    simpa only [Subfunctor.range_ι] using hi
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (restrictionIsoOfIsIso C
    (Subcomplex.isoOfRangeEq i _ e).hom (Subcomplex.isoOfRangeEq_hom_comp i _ e))).2
      (rlp_restriction C P)

/-- For an embedding with full image, if all comma diagrams admit limits then restriction to
the entire functor quasicategory is a trivial fibration. -/
theorem rlp_ι_pre_of_range_eq_fullEnhancedSubcategory
    (hi : Subcomplex.range i = B.fullEnhancedSubcategory P)
    (hC : ∀ (F : A ⟶ C) (b : B _⦋0⦌), ∃ c, slice.IsLimit (comma.π i b ≫ F) c) :
    (monomorphisms SSet.{u}).rlp ((rightKanExtensions C i).ι ≫ (pre i).app C) := by
  have ht : rightKanExtendable C i = ⊤ := by
    rw [rightKanExtendable_def, ← top_le_iff, le_fullEnhancedSubcategory_iff]
    exact fun _ _ ↦ hC _
  have : IsIso (rightKanExtendable C i).ι := (Subfunctor.eq_top_iff_isIso _).1 ht
  rw [← restriction_ι, (monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso]
  exact rlp_restriction_of_range_eq_fullEnhancedSubcategory C hi

/-- The space of strict right Kan extensions of an extendable diagram is contractible. The
fiber here is taken over the original diagram in the entire functor quasicategory. -/
theorem kanComplex_and_isWeaklyContractible_fiber_ι_pre
    (hi : Subcomplex.range i = B.fullEnhancedSubcategory P) {F : A ⟶ C}
    (hF : ∀ b, ∃ c, slice.IsLimit (comma.π i b ≫ F) c) :
    let K := fiber ((rightKanExtensions C i).ι ≫ (pre i).app C) ((ihomObj₀Equiv _ _).symm F)
    KanComplex (K : SSet) ∧ IsWeaklyContractible (K : SSet) := by
  let x : (rightKanExtendable C i : SSet) _⦋0⦌ := ⟨_, mem_rightKanExtendable_iff.2 hF⟩
  have h : fiber ((rightKanExtensions C i).ι ≫ (pre i).app C) ((ihomObj₀Equiv _ _).symm F) =
      fiber (restriction C i) x := by
    rw [← restriction_ι]
    exact fiber_comp_of_mono (restriction C i) (rightKanExtendable C i).ι x
  dsimp only
  rw [h]
  obtain ⟨_, hw⟩ := rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.1
    (rlp_restriction_of_range_eq_fullEnhancedSubcategory C hi)
  exact ⟨inferInstance, hw x⟩

/-- The strict fiber is empty precisely when there is no right Kan extension, even allowing
the comparison with the given diagram to be a homotopy. -/
theorem nonempty_fiber_ι_pre_iff_exists_isRightKanExtension
    (hi : Subcomplex.range i = B.fullEnhancedSubcategory P) (F : A ⟶ C) :
    (fiber ((rightKanExtensions C i).ι ≫ (pre i).app C)
      ((ihomObj₀Equiv _ _).symm F) : SSet).Nonempty ↔
        ∃ (G : B ⟶ C) (α : Homotopy (i ≫ G) F), IsRightKanExtension i α := by
  rw [← mem_rightKanExtendable_iff_exists_isRightKanExtension]
  constructor
  · rw [← restriction_ι]
    rintro ⟨x⟩
    have hx := fiber.app_coe_obj₀ _ x
    rw [NatTrans.comp_app_apply] at hx
    rw [← hx]
    exact ((restriction C i).app _ x.val).property
  · intro hF
    have := (kanComplex_and_isWeaklyContractible_fiber_ι_pre hi
      (mem_rightKanExtendable_iff.1 hF)).2
    exact IsWeaklyContractible.nonempty

end rightKanExtensions

end SSet
