/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Homotopic restrictions of families of functors

Let `q : X ⟶ B` be a coCartesian fibration and `f : K × Z ⟶ B` a family of maps. Two homotopic maps
`j₁, j₂ : K' ⟶ K` define equivalent restriction functors on the functors `K ⟶ X` which send the
edges in a set `M` to coCartesian edges, provided that the homotopy moves the vertices of `K'` along
edges in `M` and becomes constant in `B`.

## Main results

* `SSet.markedFamily.equivalentFunctors_restr`.

## References

* J. Lurie, *Higher Topos Theory*, §3.2.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.markedFamily

variable {X B K K' Z : SSet.{u}} {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {f' : K' ⊗ Z ⟶ B}
  {M : Set (K _⦋1⦌)} {M' : Set (K' _⦋1⦌)} {j₁ j₂ : K' ⟶ K}

/-- **Homotopic restrictions.** A homotopy from `j₁` to `j₂` through marked edges, which is constant
in the base, defines an equivalence between the restrictions along `j₁` and `j₂`. -/
theorem equivalentFunctors_restr [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q]
    (H : Homotopy j₁ j₂) (hH : H.h ▷ Z ≫ f = fst _ _ ▷ Z ≫ f')
    (hM : ∀ k, (H.component k).edge ∈ M) (h₁ : f' = j₁ ▷ Z ≫ f) (h₂ : f' = j₂ ▷ Z ≫ f)
    (hj₁ : ∀ e ∈ M', j₁.app _ e ∈ M) (hj₂ : ∀ e ∈ M', j₂.app _ e ∈ M) :
    EquivalentFunctors (restr q j₁ h₁ hj₁) (restr q j₂ h₂ hj₂) := by
  let W := markedFamily q f M
  let σ : K' ⊗ (W ⊗ Δ[1]) ⟶ (K' ⊗ Δ[1]) ⊗ W :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _))
      (snd _ _ ≫ fst _ _)
  let g : K' ⊗ (W ⊗ Δ[1]) ⟶ X := σ ≫ H.h ▷ W ≫ K ◁ ι q f M ≫ ihomFamily.ev q f
  have hg : g ≫ q = K' ◁ (fst _ _ ≫ ι q f M ≫ ihomFamily.π q f) ≫ f' := by
    simp only [g, Category.assoc, ihomFamily.ev_comp]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc, hH]
    rfl
  let G : W ⊗ Δ[1] ⟶ ihomFamily q f' := ihomFamily.lift _ g hg
  have hGev : K' ◁ G ≫ ihomFamily.ev q f' = g := ihomFamily.whiskerLeft_lift_ev _ _ _
  have hι (i : (Δ[1] : SSet.{u}) _⦋0⦌) (j : K' ⟶ K) (hj : f' = j ▷ Z ≫ f)
      (hi : CartesianMonoidalCategory.lift (𝟙 K') (const i) ≫ H.h = j) :
      CartesianMonoidalCategory.lift (𝟙 W) (const i) ≫ G =
        ι q f M ≫ ihomFamily.restr q j hj := by
    refine ihomFamily.hom_ext ?_ ?_
    · rw [Category.assoc, ihomFamily.lift_π, Category.assoc, ihomFamily.restr_π]
      rfl
    · rw [MonoidalCategory.whiskerLeft_comp_assoc, hGev, MonoidalCategory.whiskerLeft_comp_assoc,
        ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc, ← hi]
      rfl
  have hG₀ : ι₀ ≫ G = restr q j₁ h₁ hj₁ ≫ ι q f' M' :=
    (hι _ j₁ h₁ H.h₀).trans (restr_ι _ _ _).symm
  have hG₁ : ι₁ ≫ G = restr q j₂ h₂ hj₂ ≫ ι q f' M' :=
    (hι _ j₂ h₂ H.h₁).trans (restr_ι _ _ _).symm
  have hr : Subcomplex.range G ≤
      (ihomFamily q f').fullEnhancedSubcategory (ihomFamily.PreservesMarked M') := by
    rw [range_le_fullEnhancedSubcategory_iff]
    rintro ⟨w, i⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · have h : G.app _ (w, stdSimplex.obj₀Equiv.symm 0) = ((restr q j₁ h₁ hj₁).app _ w).val :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ _) w
      exact h.symm ▸ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
        ((restr q j₁ h₁ hj₁).app _ w).property
    · have h : G.app _ (w, stdSimplex.obj₀Equiv.symm 1) = ((restr q j₂ h₂ hj₂).app _ w).val :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ _) w
      exact h.symm ▸ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
        ((restr q j₂ h₂ hj₂).app _ w).property
  let G' : W ⊗ Δ[1] ⟶ markedFamily q f' M' := Subcomplex.lift G hr
  have hG' : G' ≫ ι q f' M' = G := Subcomplex.lift_ι _ _
  let H' : Homotopy (restr q j₁ h₁ hj₁) (restr q j₂ h₂ hj₂) :=
    .mk' G' (by rw [← cancel_mono (ι q f' M'), Category.assoc, hG', hG₀])
      (by rw [← cancel_mono (ι q f' M'), Category.assoc, hG', hG₁])
  have hedge {Y : SSet.{u}} (r : ihomFamily q f' ⟶ Y) (w : W _⦋0⦌) :
      ((((ihomEdgeEquiv _ _).symm H').map (evalAt w _)).map (ι q f' M' ≫ r)).edge =
        yonedaEquiv (CartesianMonoidalCategory.lift (const w) (𝟙 Δ[1]) ≫ G ≫ r) := by
    rw [Edge.map_edge, ihomEdgeEquiv_symm_map_evalAt_edge, ← yonedaEquiv_comp, Category.assoc]
    have h : G' ≫ ι q f' M' ≫ r = G ≫ r := by rw [reassoc_of% hG']
    exact congrArg (fun k ↦ yonedaEquiv (_ ≫ k)) h
  refine EquivalentFunctors.iff_exists_edge.2 ⟨(ihomEdgeEquiv _ _).symm H', ?_⟩
  refine Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _ |>.2 fun w ↦ ?_
  rw [Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _
    (ι q f' M' ≫ ihomFamily.π q f'), isCoCartesian_iff_forall_evalAt]
  refine ⟨fun k ↦ ?_, ?_⟩
  · refine (ihomFamily.preservesMarked_iff.1
      ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 w.property) (H.component k)
        (hM k)).of_edge_eq ?_
    rw [hedge, ihomFamily.comp_evalAt, ← Category.id_comp G, ← lift_whiskerLeft_assoc, hGev]
    refine congrArg ((ihomFamily.ev q f).app _) (Prod.ext (H.component_edge k) ?_)
    exact congrArg (fun x ↦ (ι q f M).app _ x) (yonedaEquiv_const_one w).symm
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id
      ((ι q f M ≫ ihomFamily.π q f).app _ w))
    rw [hedge, ihomFamily.lift_π, CartesianMonoidalCategory.lift_fst_assoc, const_comp,
      yonedaEquiv_const_one]

end SSet.markedFamily
