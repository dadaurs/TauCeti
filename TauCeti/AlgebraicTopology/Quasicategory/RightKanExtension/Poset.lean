/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PosetSquare
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice

/-!
# Diagrams on a poset extended from a subset

Let `G` be a subset of a partially ordered set `Q` and let `C` be a quasicategory. We consider the
diagrams on the nerve of `Q` whose value at every element is the limit of the values at the
elements of `G` above it. If a diagram on `G` has these limits, the diagrams of this kind which
extend it form a contractible Kan complex.

## Main declarations

* `CategoryTheory.nerve.isLimit_pointwiseCone_iff`: the pointwise condition for a right Kan
  extension along the inclusion of a subset.
* `CategoryTheory.nerve.extensionsOf`: the simplicial set of extensions of a diagram.
* `CategoryTheory.nerve.kanComplex_and_isWeaklyContractible_extensionsOf`: it is a contractible Kan
  complex.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.2.15.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MorphismProperty MonoidalCategory MonoidalClosed
  SSet.modelCategoryQuillen

namespace CategoryTheory.nerve

variable {C : SSet.{u}} {Q : Type u} [PartialOrder Q] (G : Set Q)

variable {G} in
/-- A map to the nerve with vertices in a subset factors through the nerve of the subset. -/
lemma exists_comp_incl {X : SSet.{u}} (s : X ⟶ nerve Q)
    (hs : ∀ x : X _⦋0⦌, nerveEquiv (s.app _ x) ∈ G) : ∃ t : X ⟶ nerve G, t ≫ incl G = s :=
  ⟨homOfVertex (fun x ↦ ⟨_, hs x⟩) (fun _ _ e ↦ le_of_edge s e),
    hom_ext_of_preorder fun x ↦ by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveEquiv_incl_app,
        nerveEquiv_homOfVertex_app]⟩

/-- The full subcategory of the nerve on the elements of a subset. -/
abbrev fullOn : (nerve Q).Subcomplex :=
  (nerve Q).fullEnhancedSubcategory fun x ↦ nerveEquiv x ∈ G

/-- The nerve of a subset, as a map to the full subcategory on its elements. -/
def toFullOn : nerve G ⟶ (fullOn G : SSet) :=
  Subcomplex.lift (incl G) ((range_le_fullEnhancedSubcategory_iff _ _).2 fun y ↦
    (nerveEquiv y).property)

@[reassoc (attr := simp)]
lemma toFullOn_ι : toFullOn G ≫ (fullOn G).ι = incl G := Subcomplex.lift_ι _ _

instance isIso_toFullOn : IsIso (toFullOn G) := by
  obtain ⟨t, ht⟩ := exists_comp_incl (fullOn G).ι fun x ↦
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property
  refine ⟨t, ?_, ?_⟩
  · rw [← cancel_mono (incl G), Category.assoc, ht, toFullOn_ι, Category.id_comp]
  · rw [← cancel_mono (fullOn G).ι, Category.assoc, toFullOn_ι, ht, Category.id_comp]

/-- The elements of a subset above a given one, as a map to the comma simplicial set. -/
noncomputable def toComma (x : Q) : nerve (G ∩ Set.Ici x : Set Q) ⟶ comma (fullOn G).ι (vert x) :=
  comma.lift (setMap Set.inter_subset_left ≫ toFullOn G)
    (coneMap (mem_lowerBounds_inter_Ici x)) (inl_coneMap _)
    (by rw [inr_coneMap, Category.assoc, toFullOn_ι, setMap_incl])

@[reassoc (attr := simp)]
lemma toComma_π (x : Q) : toComma G x ≫ comma.π (fullOn G).ι (vert x) =
    setMap Set.inter_subset_left ≫ toFullOn G :=
  comma.lift_π ..

@[reassoc (attr := simp)]
lemma map_toComma_coneMap (x : Q) : join.map (𝟙 _) (toComma G x) ≫
    comma.coneMap (fullOn G).ι (vert x) = coneMap (mem_lowerBounds_inter_Ici x) :=
  comma.map_lift_coneMap ..

instance isIso_toComma (x : Q) : IsIso (toComma G x) := by
  obtain ⟨t, ht⟩ := exists_comp_incl (G := G ∩ Set.Ici x)
    (comma.π (fullOn G).ι (vert x) ≫ (fullOn G).ι) fun y ↦ by
      refine ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
        ((comma.π (fullOn G).ι (vert x)).app _ y).property, ?_⟩
      have := le_of_edge (comma.coneMap (fullOn G).ι (vert x))
        (join.edgeMk (stdSimplex.obj₀Equiv.symm 0) y)
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, comma.inl_coneMap,
        ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, comma.inr_coneMap,
        const_app_zero_apply] at this
      exact this
  have h : t ≫ toComma G x ≫ comma.π _ _ ≫ (fullOn G).ι = comma.π _ _ ≫ (fullOn G).ι := by
    rw [toComma_π_assoc, toFullOn_ι, setMap_incl, ht]
  refine ⟨t, ?_, ?_⟩
  · rw [← cancel_mono (incl _), Category.assoc, ht, toComma_π_assoc, toFullOn_ι, setMap_incl,
      Category.id_comp]
  · refine comma.hom_ext ?_ (join_hom_ext_of_preorder ?_ ?_)
    · rw [← cancel_mono (fullOn G).ι]
      simpa only [Category.assoc, Category.id_comp] using h
    · rw [join.inl_map_assoc, join.inl_map_assoc]
    · rw [join.inr_map_assoc, join.inr_map_assoc, comma.inr_coneMap]
      simpa only [Category.assoc, Category.id_comp] using h

/-- The value of a diagram at an element is the limit over the comma simplicial set of a subset
exactly when it is the limit over the elements of the subset above it. -/
theorem isLimit_pointwiseCone_iff (F : nerve Q ⟶ C) (x : Q) :
    slice.IsLimit _ (comma.pointwiseCone (fullOn G).ι (vert x) F rfl) ↔ IsExtendedAt F G x := by
  have hq : toComma G x ≫ (comma.π _ _ ≫ (fullOn G).ι ≫ F) ≫ 𝟙 C = incl _ ≫ F := by
    rw [Category.comp_id, toComma_π_assoc, toFullOn_ι_assoc, setMap_incl_assoc]
  have h : (monomorphisms SSet.{u}).rlp (slice.map (toComma G x) (𝟙 C) hq) :=
    rlp_of_isIso _ _
  have := isTerminalVertex_iff_of_rlp_monomorphisms h
    (comma.pointwiseCone (fullOn G).ι (vert x) F rfl)
  have e : (slice.map (toComma G x) (𝟙 C) hq).app _
      (comma.pointwiseCone (fullOn G).ι (vert x) F rfl) =
        coneAt F (mem_lowerBounds_inter_Ici x) := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [slice.objEquiv_map_app_coe, comma.objEquiv_pointwiseCone_coe, objEquiv_coneAt,
      Category.comp_id, map_toComma_coneMap_assoc]
  rw [e] at this
  rw [slice.isLimit_iff, ← this, ← slice.isLimit_iff]
  exact ⟨fun h ↦ ⟨_, h⟩, fun h ↦ h.isLimit _⟩

variable {G}

/-- The diagrams on `Q` which restrict to a given diagram on a subset, and whose value at every
element is the limit of the values at the elements of the subset above it. -/
noncomputable def extensionsOf (f : nerve G ⟶ C) : ((ihom (nerve Q)).obj C).Subcomplex :=
  fiber ((pre (incl G)).app C) ((ihomObj₀Equiv _ C).symm f) ⊓
    fullEnhancedSubcategory _ fun F ↦ ∀ x, IsExtendedAt (ihomObj₀Equiv _ C F) G x

lemma range_le_extensionsOf_iff {Y : SSet.{u}} (g : Y ⟶ (ihom (nerve Q)).obj C)
    (f : nerve G ⟶ C) : Subcomplex.range g ≤ extensionsOf f ↔
      g ≫ (pre (incl G)).app C = const ((ihomObj₀Equiv _ C).symm f) ∧
        ∀ (y : Y _⦋0⦌) (x : Q), IsExtendedAt (ihomObj₀Equiv _ C (g.app _ y)) G x := by
  rw [extensionsOf, le_inf_iff, range_le_fiber_iff, range_le_fullEnhancedSubcategory_iff]

private lemma pre_toFullOn_comp : (pre (fullOn G).ι).app C ≫ (pre (toFullOn G)).app C =
    (pre (incl G)).app C := by
  rw [← NatTrans.comp_app, ← pre_map, toFullOn_ι]

variable [Quasicategory C]

/-- **Extensions by limits.** Let `f` be a diagram on a subset `G` of a partially ordered set which
has a limit over the elements of `G` above every element outside `G`. The diagrams which extend `f`
by these limits form a contractible Kan complex. -/
theorem kanComplex_and_isWeaklyContractible_extensionsOf (f : nerve G ⟶ C)
    (hf : ∀ x ∉ G, ∃ c, slice.IsLimit
      ((setMap Set.inter_subset_left : nerve (G ∩ Set.Ici x : Set Q) ⟶ nerve G) ≫ f) c) :
    KanComplex (extensionsOf f : SSet) ∧ IsWeaklyContractible (extensionsOf f : SSet) := by
  let f' : (fullOn G : SSet) ⟶ C := inv (toFullOn G) ≫ f
  have hf' (b : (nerve Q) _⦋0⦌) (hb : nerveEquiv b ∉ G) :
      ∃ c, slice.IsLimit (comma.π (fullOn G).ι b ≫ f') c := by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective b
    rw [Equiv.apply_symm_apply] at hb
    obtain ⟨c, hc⟩ := hf x hb
    have hq : toComma G x ≫ (comma.π _ _ ≫ f') ≫ 𝟙 C = setMap Set.inter_subset_left ≫ f := by
      rw [Category.comp_id, toComma_π_assoc, IsIso.hom_inv_id_assoc]
    have h : (monomorphisms SSet.{u}).rlp (slice.map (toComma G x) (𝟙 C) hq) :=
      rlp_of_isIso _ _
    obtain ⟨c', rfl⟩ := app_surjective_of_rlp_monomorphisms h _ c
    exact ⟨c', (slice.isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms h c').1
      ((slice.isLimit_iff _).1 hc))⟩
  obtain ⟨F, hF, hF'⟩ := exists_forall_isLimit_pointwiseCone_fullEnhancedSubcategory_ι hf'
  let r := rightKanExtensions.restriction C (fullOn G).ι
  let y : (rightKanExtendable C (fullOn G).ι : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ C).symm f', mem_rightKanExtendable_iff.2 fun b ↦ ⟨_, hF' b⟩⟩
  obtain ⟨h₁, h₂⟩ := rightKanExtensions.kanComplex_and_isWeaklyContractible_fiber C _ y
  have hy : (rightKanExtendable C (fullOn G).ι).ι.app _ y = (ihomObj₀Equiv _ C).symm f' := rfl
  -- Both simplicial sets consist of the same simplices of the simplicial set of diagrams.
  let a : (fiber r y : SSet) ⟶ (ihom (nerve Q)).obj C :=
    (fiber r y).ι ≫ (rightKanExtensions C (fullOn G).ι).ι
  have ha : a ≫ (pre (fullOn G).ι).app C = const ((ihomObj₀Equiv _ C).symm f') := by
    rw [Category.assoc, ← rightKanExtensions.restriction_ι, fiber.ι_comp_assoc, const_comp, hy]
  have hrange : Subcomplex.range a ≤ extensionsOf f := by
    refine (range_le_extensionsOf_iff _ _).2 ⟨?_, fun z x ↦ ?_⟩
    · rw [← pre_toFullOn_comp, reassoc_of% ha, const_comp, pre_app_app_ihomObj₀Equiv_symm,
        IsIso.hom_inv_id_assoc]
    · exact (isLimit_pointwiseCone_iff G _ x).1
        ((mem_rightKanExtensions_obj_zero_iff _).1 ((fiber r y).ι.app _ z).property (vert x))
  obtain ⟨h₃, h₄⟩ := (range_le_extensionsOf_iff (extensionsOf f).ι f).1 (by simp)
  let b : (extensionsOf f : SSet) ⟶ (rightKanExtensions C (fullOn G).ι : SSet) :=
    Subcomplex.lift (extensionsOf f).ι (by
      rw [rightKanExtensions_def]
      refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun z v ↦ ?_
      obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
      exact (isLimit_pointwiseCone_iff G _ x).2 (h₄ z x))
  have hb : b ≫ r = const y := by
    rw [← cancel_mono (rightKanExtendable C (fullOn G).ι).ι, Category.assoc,
      rightKanExtensions.restriction_ι, Subcomplex.lift_ι_assoc, const_comp, hy]
    have : IsIso ((pre (toFullOn G)).app C) :=
      inferInstanceAs (IsIso ((internalHom.map (toFullOn G).op).app C))
    rw [← cancel_mono ((pre (toFullOn G)).app C), Category.assoc, pre_toFullOn_comp, h₃, const_comp,
      pre_app_app_ihomObj₀Equiv_symm, IsIso.hom_inv_id_assoc]
  let e : (fiber r y : SSet) ≅ (extensionsOf f : SSet) :=
    { hom := Subcomplex.lift a hrange
      inv := fiber.lift b r y hb
      hom_inv_id := by
        rw [← cancel_mono (fiber r y).ι, ← cancel_mono (rightKanExtensions C (fullOn G).ι).ι]
        simp only [Category.assoc, fiber.lift_ι_assoc, b, Subcomplex.lift_ι, Category.id_comp, a]
      inv_hom_id := by
        rw [← cancel_mono (extensionsOf f).ι]
        simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp, a, fiber.lift_ι_assoc, b] }
  have : IsIso e.inv := e.isIso_inv
  have : HomotopicalAlgebra.Fibration e.inv :=
    (HomotopicalAlgebra.fibration_iff _).2 (by rw [fibrations_eq]; exact rlp_of_isIso _ _)
  exact ⟨HomotopicalAlgebra.isFibrant_of_fibration e.inv, .of_iso e⟩

end CategoryTheory.nerve
