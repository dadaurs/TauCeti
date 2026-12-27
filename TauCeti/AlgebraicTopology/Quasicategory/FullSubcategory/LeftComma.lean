/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Join

/-!
# Slices of full subcategories over a vertex

Let `S` be the full enhanced subcategory of a simplicial set `C` on the vertices satisfying `P`, and
`x` a vertex of `C`. The simplicial set `S ×_C C_{/x}` is the full enhanced subcategory of the slice
`C_{/x}` on the edges `y ⟶ x` whose source satisfies `P`
(`SSet.leftComma.fullEnhancedSubcategoryIso`). Hence finality of a map to `S ×_C C_{/x}` can be
tested in the slice (`SSet.leftComma.isFinal_iff_of_fullEnhancedSubcategory`).

The comma simplicial set `K ×_S S_{/y}` of a map `K ⟶ S` over a vertex `y` of `S` is that of the
composite map `K ⟶ C` (`SSet.leftComma.fullSubcategoryIso`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.11 and Theorem 4.1.3.1.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

/-- The preimage of a subcomplex is its base change. -/
theorem Subcomplex.isPullback_fromPreimage {X Y : SSet.{u}} (A : X.Subcomplex) (f : Y ⟶ X) :
    IsPullback (A.fromPreimage f) (A.preimage f).ι A.ι f := by
  have h (s : PullbackCone A.ι f) : Subcomplex.range s.snd ≤ A.preimage f := by
    rintro n _ ⟨y, rfl⟩
    have := congr(($(s.condition).app _ y))
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at this
    change f.app _ (s.snd.app _ y) ∈ A.obj _
    rw [← this]
    exact (s.fst.app _ y).property
  refine ⟨⟨A.fromPreimage_ι f⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Subcomplex.lift s.snd (h s)) (fun s ↦ ?_) (fun s ↦ ?_) fun s m _ hm ↦ ?_⟩⟩
  · rw [← cancel_mono A.ι, Category.assoc, A.fromPreimage_ι, Subcomplex.lift_ι_assoc, s.condition]
  · exact Subcomplex.lift_ι _ _
  · rw [← cancel_mono (A.preimage f).ι, hm, Subcomplex.lift_ι]

/-- The slice of a full enhanced subcategory `S` of `C` over a diagram is the base change to `S` of
the slice of `C`. -/
theorem slice.isPullback_map_fullEnhancedSubcategory_ι {C K : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet)) {q : K ⟶ C}
    (h : 𝟙 K ≫ p ≫ (C.fullEnhancedSubcategory P).ι = q) :
    IsPullback (slice.map (𝟙 K) (C.fullEnhancedSubcategory P).ι h)
      (slice.π p) (slice.π q) (C.fullEnhancedSubcategory P).ι := by
  subst h
  refine ⟨⟨slice.map_π _ _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ slice.homEquiv.symm
    ⟨Subcomplex.lift (slice.homEquiv s.fst).val ?_, ?_⟩) ?_ ?_ ?_⟩⟩
  · rw [join.range_le_fullEnhancedSubcategory_iff, (slice.homEquiv s.fst).property,
      ← slice.comp_π, s.condition]
    exact ⟨(range_le_fullEnhancedSubcategory_iff _ _).2 fun z ↦
        (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (s.snd.app _ z).property,
      (range_le_fullEnhancedSubcategory_iff _ _).2 fun z ↦
        (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (p.app _ z).property⟩
  · rw [← cancel_mono (C.fullEnhancedSubcategory P).ι, Category.assoc, Subcomplex.lift_ι,
      (slice.homEquiv s.fst).property, Category.id_comp]
  · intro s
    apply slice.hom_ext
    rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Subcomplex.lift_ι, join.map_id]
    exact Category.id_comp _
  · intro s
    rw [← cancel_mono (C.fullEnhancedSubcategory P).ι, slice.comp_π, Equiv.apply_symm_apply,
      Category.assoc, Subcomplex.lift_ι, ← slice.comp_π, s.condition]
  · intro s m hm _
    apply slice.hom_ext
    rw [← cancel_mono (C.fullEnhancedSubcategory P).ι, Equiv.apply_symm_apply, Subcomplex.lift_ι,
      ← hm, slice.homEquiv_comp_map_coe, join.map_id]
    exact (Category.id_comp _).symm

namespace leftComma

/-- The comma simplicial sets `K ×_S S_{/y}` of a map to a full enhanced subcategory `S` of `C` are
those of the composite map to `C`. -/
noncomputable def fullSubcategoryIso {C K : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (f : K ⟶ C.fullEnhancedSubcategory P) (y : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    leftComma f y ≅ leftComma (f ≫ (C.fullEnhancedSubcategory P).ι)
      ((C.fullEnhancedSubcategory P).ι.app _ y) :=
  ((leftComma.isPullback f y).flip.paste_horiz
    (slice.isPullback_map_fullEnhancedSubcategory_ι P (const y)
      (by rw [Category.id_comp, const_comp])).flip.flip).isoIsPullback _ _
      (leftComma.isPullback _ _).flip

@[reassoc (attr := simp)]
lemma fullSubcategoryIso_hom_π {C K : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (f : K ⟶ C.fullEnhancedSubcategory P) (y : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    (fullSubcategoryIso P f y).hom ≫ π _ _ = π f y :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

variable {C K : SSet.{u}} (P : C _⦋0⦌ → Prop) (x : C _⦋0⦌)

/-- For the full enhanced subcategory `S` of `C` on `P`, the simplicial set `S ×_C C_{/x}` is the
full enhanced subcategory of the slice on the edges whose source satisfies `P`. -/
noncomputable def fullEnhancedSubcategoryIso :
    leftComma (C.fullEnhancedSubcategory P).ι x ≅
      ((slice (const x : Δ[0] ⟶ C)).fullEnhancedSubcategory
        fun y ↦ P ((slice.π _).app _ y) : SSet) :=
  (isPullback _ x).isoIsPullback _ _
    (Subcomplex.isPullback_fromPreimage (C.fullEnhancedSubcategory P) (slice.π _)) ≪≫
      eqToIso (by rw [preimage_fullEnhancedSubcategory])

@[reassoc (attr := simp)]
lemma fullEnhancedSubcategoryIso_hom_ι :
    (fullEnhancedSubcategoryIso P x).hom ≫ Subcomplex.ι _ = toSlice _ x := by
  have h {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B) (h' : (A : SSet) = B) :
      (eqToIso h').hom ≫ B.ι = A.ι := by
    subst h
    exact Category.id_comp _
  rw [fullEnhancedSubcategoryIso, Iso.trans_hom, Category.assoc,
    h (preimage_fullEnhancedSubcategory (P := P) _), IsPullback.isoIsPullback_hom_snd]

variable {P x}

/-- Finality of a map to `S ×_C C_{/x}`, where `S` is a full enhanced subcategory of `C`, can be
tested in the slice `C_{/x}`. -/
theorem isFinal_iff_of_fullEnhancedSubcategory
    (f : K ⟶ leftComma (C.fullEnhancedSubcategory P).ι x) :
    IsFinal f ↔ ∀ y : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌, P ((slice.π _).app _ y) →
      IsWeaklyContractible (comma (f ≫ toSlice _ x) y) := by
  have h : (monomorphisms SSet.{u}).rlp (fullEnhancedSubcategoryIso P x).hom :=
    (monomorphisms SSet.{u}).rlp.of_isIso _
  rw [← isFinal_postcomp_iff_of_rlp_monomorphisms h, SSet.isFinal_iff_of_fullEnhancedSubcategory]
  simp only [Category.assoc, fullEnhancedSubcategoryIso_hom_ι]

end leftComma

end SSet
