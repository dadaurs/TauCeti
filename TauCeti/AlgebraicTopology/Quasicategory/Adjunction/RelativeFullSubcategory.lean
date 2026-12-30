/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Relative
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy

/-!
# Restriction of relative adjunctions to full subcategories

Let `F : C ⇄ D : G` be an adjunction relative to `S`, and let `P`, `Q` and `R` be predicates on the
objects of `C`, `D` and `S`. If `F` and `G` exchange the objects with `P` and the objects with `Q`,
and these lie over objects with `R`, then `F` and `G` restrict to an adjunction between the full
subcategories, relative to the full subcategory of `S`.

## Main definitions

* `SSet.RelativeAdjunction.restrict`: the restricted relative adjunction.

## Main results

* `SSet.RelativeAdjunction.isIso_zigzag_restrict`: the composites `F c ⟶ F G F c ⟶ F c` of the
  restriction are equivalences if those of the given adjunction are.

## References

* J. Lurie, *Higher Algebra*, §7.3.2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

open HomotopyCategory

variable {C D S : SSet.{u}}

namespace RelativeAdjunction

variable {p : C ⟶ S} {q : D ⟶ S} (A : RelativeAdjunction p q) {P : C _⦋0⦌ → Prop}
  {Q : D _⦋0⦌ → Prop} {R : S _⦋0⦌ → Prop}

/-- A family of simplices in a full subcategory, from its values at the vertices. -/
private lemma range_le {K X : SSet.{u}} {T : X _⦋0⦌ → Prop} {n : ℕ} (h : K ⊗ Δ[n] ⟶ X)
    (H : ∀ k i, T (h.app _ (k, stdSimplex.obj₀Equiv.symm i))) :
    Subcomplex.range h ≤ X.fullEnhancedSubcategory T := by
  rw [range_le_fullEnhancedSubcategory_iff]
  rintro ⟨k, i⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  exact H k i

private lemma h_app_zero {K X : SSet.{u}} {f g : K ⟶ X} (H : Homotopy f g) (k : K _⦋0⦌) :
    H.h.app _ (k, stdSimplex.obj₀Equiv.symm 0) = f.app _ k :=
  ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ _) k

private lemma h_app_one {K X : SSet.{u}} {f g : K ⟶ X} (H : Homotopy f g) (k : K _⦋0⦌) :
    H.h.app _ (k, stdSimplex.obj₀Equiv.symm 1) = g.app _ k :=
  ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ _) k

/-- A homotopy between functors which take values in a full subcategory does so. -/
private lemma range_homotopy_le {K X : SSet.{u}} {T' : K _⦋0⦌ → Prop} {T : X _⦋0⦌ → Prop}
    {f g : K ⟶ X} (H : Homotopy f g) (hf : ∀ k, T' k → T (f.app _ k))
    (hg : ∀ k, T' k → T (g.app _ k)) :
    Subcomplex.range ((K.fullEnhancedSubcategory T').ι ▷ _ ≫ H.h) ≤
      X.fullEnhancedSubcategory T :=
  range_le _ fun k i ↦ by
    have hk := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 k.property
    fin_cases i
    · exact (h_app_zero H _).symm ▸ hf _ hk
    · exact (h_app_one H _).symm ▸ hg _ hk

private lemma triangle_app_zero (d : D _⦋0⦌) :
    A.triangle.app _ (d, stdSimplex.obj₀Equiv.symm 0) = A.right.app _ d := by
  refine Eq.trans ?_ (h_app_zero A.unit (A.right.app _ d))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app A.δ_two_triangle _)
    ((d, stdSimplex.obj₀Equiv.symm 0) : (D ⊗ Δ[1]) _⦋0⦌))
  exact congrArg (A.triangle.app _) (Prod.ext rfl (by ext j; fin_cases j; rfl))

private lemma triangle_app_one (d : D _⦋0⦌) : A.triangle.app _ (d, stdSimplex.obj₀Equiv.symm 1) =
    A.right.app _ (A.left.app _ (A.right.app _ d)) := by
  refine Eq.trans ?_ (h_app_one A.unit (A.right.app _ d))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app A.δ_two_triangle _)
    ((d, stdSimplex.obj₀Equiv.symm 1) : (D ⊗ Δ[1]) _⦋0⦌))
  exact congrArg (A.triangle.app _) (Prod.ext rfl (by ext j; fin_cases j; rfl))

private lemma triangle_app_two (d : D _⦋0⦌) :
    A.triangle.app _ (d, stdSimplex.obj₀Equiv.symm 2) = A.right.app _ d := by
  refine Eq.trans ?_ (congrArg (A.right.app _) (h_app_one A.counit d))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app A.δ_zero_triangle _)
    ((d, stdSimplex.obj₀Equiv.symm 1) : (D ⊗ Δ[1]) _⦋0⦌))
  exact congrArg (A.triangle.app _) (Prod.ext rfl (by ext j; fin_cases j; rfl))

variable (hP : ∀ c, P c → R (p.app _ c)) (hQ : ∀ d, Q d → R (q.app _ d))
  (hF : ∀ c, P c → Q (A.left.app _ c)) (hG : ∀ d, Q d → P (A.right.app _ d))

include hF hG in
private lemma range_unit_le : Subcomplex.range ((C.fullEnhancedSubcategory P).ι ▷ _ ≫ A.unit.h) ≤
    C.fullEnhancedSubcategory P := by
  refine range_homotopy_le A.unit ?_ ?_
  · exact fun _ h ↦ h
  · exact fun c h ↦ hG _ (hF c h)

include hF hG in
private lemma range_counit_le :
    Subcomplex.range ((D.fullEnhancedSubcategory Q).ι ▷ _ ≫ A.counit.h) ≤
      D.fullEnhancedSubcategory Q := by
  refine range_homotopy_le A.counit ?_ ?_
  · exact fun d h ↦ hF _ (hG d h)
  · exact fun _ h ↦ h

private noncomputable def restrictUnit : Homotopy (𝟙 (C.fullEnhancedSubcategory P : SSet))
    (fullEnhancedSubcategory.map A.left hF ≫ fullEnhancedSubcategory.map A.right hG) :=
  let h := Subcomplex.lift _ (A.range_unit_le hF hG)
  have hh : h ≫ Subcomplex.ι _ = Subcomplex.ι _ ▷ _ ≫ A.unit.h := Subcomplex.lift_ι _ _
  .mk' h (by rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hh]; simp [ι₀_comp_assoc])
    (by rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hh]; simp)

private noncomputable def restrictCounit :
    Homotopy (fullEnhancedSubcategory.map A.right hG ≫ fullEnhancedSubcategory.map A.left hF)
      (𝟙 (D.fullEnhancedSubcategory Q : SSet)) :=
  let h := Subcomplex.lift _ (A.range_counit_le hF hG)
  have hh : h ≫ Subcomplex.ι _ = Subcomplex.ι _ ▷ _ ≫ A.counit.h := Subcomplex.lift_ι _ _
  .mk' h (by rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hh]; simp)
    (by rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hh]; simp)

/-- **Restriction of a relative adjunction to full subcategories** which are exchanged by the two
functors. -/
noncomputable def restrict :
    RelativeAdjunction (fullEnhancedSubcategory.map p hP) (fullEnhancedSubcategory.map q hQ) where
  left := fullEnhancedSubcategory.map A.left hF
  right := fullEnhancedSubcategory.map A.right hG
  left_comp := by rw [← cancel_mono (Subcomplex.ι _)]; simp
  right_comp := by rw [← cancel_mono (Subcomplex.ι _)]; simp
  unit := A.restrictUnit hF hG
  counit := A.restrictCounit hF hG
  unit_comp := by rw [← cancel_mono (Subcomplex.ι _)]; simp [restrictUnit]
  counit_comp := by rw [← cancel_mono (Subcomplex.ι _)]; simp [restrictCounit]
  triangle := Subcomplex.lift ((Subcomplex.ι _) ▷ _ ≫ A.triangle) (range_le _ fun d i ↦ by
    have hd := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 d.property
    fin_cases i
    · exact (A.triangle_app_zero _).symm ▸ hG _ hd
    · exact (A.triangle_app_one _).symm ▸ hG _ (hF _ (hG _ hd))
    · exact (A.triangle_app_two _).symm ▸ hG _ hd)
  δ_two_triangle := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp [restrictUnit, whisker_exchange_assoc, ← comp_whiskerRight_assoc, -comp_whiskerRight]
  δ_zero_triangle := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp [restrictCounit, whisker_exchange_assoc]
  δ_one_triangle := by rw [← cancel_mono (Subcomplex.ι _)]; simp [whisker_exchange_assoc]
  triangle_comp := by rw [← cancel_mono (Subcomplex.ι _)]; simp

@[reassoc (attr := simp)]
lemma restrict_left_ι : (A.restrict hP hQ hF hG).left ≫ (D.fullEnhancedSubcategory Q).ι =
    (C.fullEnhancedSubcategory P).ι ≫ A.left :=
  fullEnhancedSubcategory.map_ι _ _

@[reassoc (attr := simp)]
lemma restrict_right_ι : (A.restrict hP hQ hF hG).right ≫ (C.fullEnhancedSubcategory P).ι =
    (D.fullEnhancedSubcategory Q).ι ≫ A.right :=
  fullEnhancedSubcategory.map_ι _ _

lemma restrict_left : (A.restrict hP hQ hF hG).left = fullEnhancedSubcategory.map A.left hF :=
  (rfl)

lemma restrict_right : (A.restrict hP hQ hF hG).right = fullEnhancedSubcategory.map A.right hG :=
  (rfl)

private lemma restrict_unit_h_ι : (A.restrict hP hQ hF hG).unit.h ≫
    (C.fullEnhancedSubcategory P).ι = (C.fullEnhancedSubcategory P).ι ▷ _ ≫ A.unit.h :=
  Subcomplex.lift_ι _ (A.range_unit_le hF hG)

private lemma restrict_counit_h_ι : (A.restrict hP hQ hF hG).counit.h ≫
    (D.fullEnhancedSubcategory Q).ι = (D.fullEnhancedSubcategory Q).ι ▷ _ ≫ A.counit.h :=
  Subcomplex.lift_ι _ (A.range_counit_le hF hG)

/-- The unit of the restricted adjunction is the unit of the given one. -/
lemma restrict_unit_component_edge (c : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    (C.fullEnhancedSubcategory P).ι.app _ ((A.restrict hP hQ hF hG).unit.component c).edge =
      (A.unit.component c.val).edge := by
  rw [Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc,
    restrict_unit_h_ι, lift_whiskerRight_assoc, const_comp]
  rfl

/-- The counit of the restricted adjunction is the counit of the given one. -/
lemma restrict_counit_component_edge (d : (D.fullEnhancedSubcategory Q : SSet) _⦋0⦌) :
    (D.fullEnhancedSubcategory Q).ι.app _ ((A.restrict hP hQ hF hG).counit.component d).edge =
      (A.counit.component d.val).edge := by
  rw [Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc,
    restrict_counit_h_ι, lift_whiskerRight_assoc, const_comp]
  rfl

/-- The composites `F c ⟶ F G F c ⟶ F c` remain equivalences after restriction to full
subcategories. -/
theorem isIso_zigzag_restrict [D.Quasicategory] (h : ∀ c, IsIso (A.zigzag c))
    (c : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    IsIso ((A.restrict hP hQ hF hG).zigzag c) := by
  obtain ⟨m, hm⟩ := homMk_surjective ((A.restrict hP hQ hF hG).zigzag c)
  have hm' : homMk (m.map (D.fullEnhancedSubcategory Q).ι) =
      (mapHomotopyCategory (D.fullEnhancedSubcategory Q).ι).map
        ((A.restrict hP hQ hF hG).zigzag c) := by rw [← hm]; rfl
  rw [← hm, ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    ← Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff,
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, hm', zigzag_def, Functor.map_comp]
  have h₀ := h c.val
  rw [zigzag_def] at h₀
  refine isIso_homMk_comp_homMk_of_edge_eq ?_ ?_ h₀
  · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (A.restrict_left_ι hP hQ hF hG) _)
      _).trans (congrArg (A.left.app _) (A.restrict_unit_component_edge hP hQ hF hG c))).symm
  · refine Eq.trans ?_ (A.restrict_counit_component_edge hP hQ hF hG _).symm
    exact congrArg (fun d ↦ (A.counit.component d).edge)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (A.restrict_left_ι hP hQ hF hG) _) c).symm

end RelativeAdjunction

end SSet
