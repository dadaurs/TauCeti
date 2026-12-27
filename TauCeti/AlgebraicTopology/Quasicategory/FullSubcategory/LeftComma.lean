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

/-!
# Slices of full subcategories over a vertex

Let `S` be the full enhanced subcategory of a simplicial set `C` on the vertices satisfying `P`, and
`x` a vertex of `C`. The simplicial set `S ×_C C_{/x}` is the full enhanced subcategory of the slice
`C_{/x}` on the edges `y ⟶ x` whose source satisfies `P`
(`SSet.leftComma.fullEnhancedSubcategoryIso`). Hence finality of a map to `S ×_C C_{/x}` can be
tested in the slice (`SSet.leftComma.isFinal_iff_of_fullEnhancedSubcategory`).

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

namespace leftComma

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
