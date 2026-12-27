/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Cocone
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Op
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# The universal property of left Kan extensions along full subcategories

Let `i : A ⟶ B` be a map of simplicial sets and `D` a simplicial set. The maps `G : B ⟶ D` all of
whose pointwise cocones along `i` are colimit cocones span a full subcategory
`SSet.leftKanExtensions D i` of `Fun(B, D)`, and the maps `F : A ⟶ D` whose comma diagrams have
colimits span a full subcategory `SSet.leftKanExtendable D i` of `Fun(A, D)`. If `i` is the
inclusion of a full subcategory of a quasicategory `B` and `D` is a quasicategory, then restriction
along `i` is a trivial fibration from the first to the second
(`SSet.leftKanExtensions.rlp_restriction`).

This is the dual of `SSet.rightKanExtensions.rlp_restriction`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.2.15, for a base that is a point.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial

namespace SSet

variable {A A' B D : SSet.{u}}

section defs

variable (D) (i : A ⟶ B)

/-- The full subcategory of `Fun(B, D)` on the maps `G : B ⟶ D` all of whose pointwise cocones along
`i : A ⟶ B` are colimit cocones, that is on the left Kan extensions of their restrictions to `A`. -/
def leftKanExtensions : ((ihom B).obj D).Subcomplex :=
  ((ihom B).obj D).fullEnhancedSubcategory fun G ↦
    ∀ b : B _⦋0⦌, coslice.IsColimit _ (leftComma.pointwiseCocone i b (ihomObj₀Equiv B D G))

/-- The full subcategory of `Fun(A, D)` on the maps `F : A ⟶ D` such that, for every vertex `b` of
`B`, the diagram `A ×_B B_{/b} ⟶ A ⟶ D` has a colimit cocone. -/
def leftKanExtendable : ((ihom A).obj D).Subcomplex :=
  ((ihom A).obj D).fullEnhancedSubcategory fun F ↦
    ∀ b : B _⦋0⦌, ∃ c, coslice.IsColimit (leftComma.π i b ≫ ihomObj₀Equiv A D F) c

/-- The full-subcategory presentation of `SSet.leftKanExtensions`. -/
lemma leftKanExtensions_def : leftKanExtensions D i =
    ((ihom B).obj D).fullEnhancedSubcategory fun G ↦
      ∀ b : B _⦋0⦌, coslice.IsColimit _ (leftComma.pointwiseCocone i b (ihomObj₀Equiv B D G)) :=
  (rfl)

/-- The full-subcategory presentation of `SSet.leftKanExtendable`. -/
lemma leftKanExtendable_def : leftKanExtendable D i =
    ((ihom A).obj D).fullEnhancedSubcategory fun F ↦
      ∀ b : B _⦋0⦌, ∃ c, coslice.IsColimit (leftComma.π i b ≫ ihomObj₀Equiv A D F) c :=
  (rfl)

/-- The left Kan extensions along `i` with values in a quasicategory form a quasicategory. -/
instance quasicategory_leftKanExtensions [Quasicategory D] :
    Quasicategory (leftKanExtensions D i : SSet) := by
  rw [leftKanExtensions_def]
  infer_instance

/-- The maps to a quasicategory that have left Kan extensions along `i` form a quasicategory. -/
instance quasicategory_leftKanExtendable [Quasicategory D] :
    Quasicategory (leftKanExtendable D i : SSet) := by
  rw [leftKanExtendable_def]
  infer_instance

variable {D i}

/-- A map `G` lies in `leftKanExtensions D i` exactly when its pointwise cocones are colimit
cocones. -/
lemma mem_leftKanExtensions_iff {G : B ⟶ D} :
    (ihomObj₀Equiv B D).symm G ∈ (leftKanExtensions D i).obj _ ↔
      ∀ b : B _⦋0⦌, coslice.IsColimit _ (leftComma.pointwiseCocone i b G) := by
  rw [leftKanExtensions_def, mem_fullEnhancedSubcategory_obj_zero_iff, Equiv.apply_symm_apply]

/-- A map `F` lies in `leftKanExtendable D i` exactly when the comma diagrams have colimit
cocones. -/
lemma mem_leftKanExtendable_iff {F : A ⟶ D} :
    (ihomObj₀Equiv A D).symm F ∈ (leftKanExtendable D i).obj _ ↔
      ∀ b : B _⦋0⦌, ∃ c, coslice.IsColimit (leftComma.π i b ≫ F) c := by
  rw [leftKanExtendable_def, mem_fullEnhancedSubcategory_obj_zero_iff, Equiv.apply_symm_apply]

variable (D i)

/-- The restriction along `i : A ⟶ B` of left Kan extensions, as a map between full subcategories
of `Fun(B, D)` and `Fun(A, D)`. -/
noncomputable def leftKanExtensions.restriction :
    (leftKanExtensions D i : SSet) ⟶ (leftKanExtendable D i : SSet) :=
  fullEnhancedSubcategory.map ((pre i).app D) fun G hG b ↦ by
    obtain ⟨G, rfl⟩ := (ihomObj₀Equiv B D).symm.surjective G
    rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
    exact ⟨_, mem_leftKanExtensions_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hG) b⟩

/-- The restriction of left Kan extensions is induced by precomposition with `i`. -/
@[reassoc (attr := simp)]
lemma leftKanExtensions.restriction_ι :
    leftKanExtensions.restriction D i ≫ (leftKanExtendable D i).ι =
      (leftKanExtensions D i).ι ≫ (pre i).app D :=
  fullEnhancedSubcategory.map_ι _ _

end defs

section op

/-- The diagram of `F` at `b` has a colimit exactly when the diagram of `Fᵒᵖ` at `b` has a limit. -/
private lemma exists_isColimit_leftComma_iff (i : A ⟶ B) (F : A ⟶ D) (b : B _⦋0⦌) :
    (∃ c, coslice.IsColimit (leftComma.π i b ≫ F) c) ↔
      ∃ c, slice.IsLimit (comma.π (opFunctor.map i) (B.opObjEquiv.symm b) ≫ opFunctor.map F) c := by
  rw [coslice.exists_isColimit_iff_exists_isLimit_op]
  exact slice.exists_isLimit_iff_of_isIso (leftComma.opIso i b).hom (𝟙 _)
    (by rw [Category.comp_id, leftComma.opIso_hom_π_assoc, Functor.map_comp])

/-- An isomorphism matching vertex predicates restricts to the full subcategories they define. -/
private lemma exists_iso_of_eq {X Y : SSet.{u}} {S : X.Subcomplex} {T : Y.Subcomplex}
    {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop} (hS : S = X.fullEnhancedSubcategory P)
    (hT : T = Y.fullEnhancedSubcategory Q) (e : X ≅ Y) (h : ∀ x, P x ↔ Q (e.hom.app _ x)) :
    ∃ α : (S : SSet) ≅ T, α.hom ≫ T.ι = S.ι ≫ e.hom := by
  subst hS hT
  exact ⟨_, fullEnhancedSubcategory.isoOfIso_hom_ι e h⟩

/-- A variant of `SSet.exists_iso_of_eq` for an isomorphism from an opposite. -/
private lemma exists_opIso_of_eq {X Y : SSet.{u}} {S : X.Subcomplex} {T : Y.Subcomplex}
    {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop} (hS : S = X.fullEnhancedSubcategory P)
    (hT : T = Y.fullEnhancedSubcategory Q) (e : X.op ≅ Y)
    (h : ∀ x, P x ↔ Q (e.hom.app _ (opObjEquiv.symm x))) :
    ∃ α : (S : SSet).op ≅ T, α.hom ≫ T.ι = opFunctor.map S.ι ≫ e.hom := by
  obtain ⟨α, hα⟩ := exists_iso_of_eq (T := T) (P := fun x ↦ P (opObjEquiv x)) rfl hT e
    fun x ↦ h (opObjEquiv x)
  subst hS
  exact ⟨fullEnhancedSubcategory.opIso P ≪≫ α, by
    rw [Iso.trans_hom, Category.assoc, hα, fullEnhancedSubcategory.opIso_hom_ι_assoc]⟩

/-- Restriction of left Kan extensions is a trivial fibration exactly when restriction of right Kan
extensions along the opposite map is one. -/
private lemma rlp_restriction_iff_op (D : SSet.{u}) (i : A ⟶ B) :
    (monomorphisms SSet.{u}).rlp (leftKanExtensions.restriction D i) ↔
      (monomorphisms SSet.{u}).rlp (rightKanExtensions.restriction D.op (opFunctor.map i)) := by
  obtain ⟨α, hα⟩ := exists_opIso_of_eq (leftKanExtensions_def D i)
    (rightKanExtensions_def D.op (opFunctor.map i)) (ihomOpIso B D) fun G ↦ by
      obtain ⟨G, rfl⟩ := (ihomObj₀Equiv B D).symm.surjective G
      rw [ihomOpIso_hom_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← B.opObjEquiv.symm.forall_congr_right]
      exact forall_congr' fun b ↦ leftComma.isColimit_pointwiseCocone_iff_isLimit_op i b G
  obtain ⟨β, hβ⟩ := exists_opIso_of_eq (leftKanExtendable_def D i)
    (rightKanExtendable_def D.op (opFunctor.map i)) (ihomOpIso A D) fun F ↦ by
      obtain ⟨F, rfl⟩ := (ihomObj₀Equiv A D).symm.surjective F
      rw [ihomOpIso_hom_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← B.opObjEquiv.symm.forall_congr_right]
      exact forall_congr' fun b ↦ exists_isColimit_leftComma_iff i F b
  have w : α.hom ≫ rightKanExtensions.restriction D.op (opFunctor.map i) =
      opFunctor.map (leftKanExtensions.restriction D i) ≫ β.hom := by
    rw [← cancel_mono (rightKanExtendable _ _).ι, Category.assoc, Category.assoc,
      rightKanExtensions.restriction_ι, hβ, ← Functor.map_comp_assoc,
      leftKanExtensions.restriction_ι, reassoc_of% hα,
      ← opFunctor_map_pre_app_comp_ihomOpIso_hom, Functor.map_comp, Category.assoc]
  rw [← rlp_monomorphisms_opFunctor_map_iff]
  exact (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (Arrow.isoMk α β w)

end op

section iso

variable (D) (e : A' ≅ A) (i : A ⟶ B) (b : B _⦋0⦌)

private lemma isIso_map_iso_comp : IsIso (comma.map (b := b) e.hom (rfl : e.hom ≫ i = _)) :=
  (MorphismProperty.isomorphisms SSet).of_isPullback (comma.isPullback_map e.hom rfl)
    (inferInstanceAs (IsIso e.hom))

/-- Restriction of right Kan extensions along `i` is a trivial fibration if and only if restriction
along the composite of `i` with an isomorphism is one. -/
private lemma rlp_restriction_iso_comp_iff :
    (monomorphisms SSet.{u}).rlp (rightKanExtensions.restriction D (e.hom ≫ i)) ↔
      (monomorphisms SSet.{u}).rlp (rightKanExtensions.restriction D i) := by
  obtain ⟨α, hα⟩ := exists_iso_of_eq (rightKanExtensions_def D i)
    (rightKanExtensions_def D (e.hom ≫ i)) (Iso.refl _) fun G ↦ forall_congr' fun b ↦ by
      have := isIso_map_iso_comp e i b
      rw [← slice.isLimit_map_iff_of_isIso
        (q := comma.π (e.hom ≫ i) b ≫ (e.hom ≫ i) ≫ ihomObj₀Equiv B D G)
        (comma.map (b := b) e.hom rfl) (𝟙 D) (by
          rw [Category.comp_id, comma.map_π_assoc, Category.assoc])]
      refine slice.isLimit_iff_of_val_eq ?_
      rw [slice.objEquiv_map_app_coe, comma.objEquiv_pointwiseCone_coe, Category.comp_id,
        comma.map_coneMap_assoc]
      exact (comma.objEquiv_pointwiseCone_coe _ _ _ _).symm
  obtain ⟨β, hβ⟩ := exists_iso_of_eq (rightKanExtendable_def D i)
    (rightKanExtendable_def D (e.hom ≫ i)) (asIso ((pre e.hom).app D)) fun F ↦
      forall_congr' fun b ↦ by
        obtain ⟨F, rfl⟩ := (ihomObj₀Equiv A D).symm.surjective F
        have := isIso_map_iso_comp e i b
        rw [asIso_hom, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact (slice.exists_isLimit_iff_of_isIso (comma.map (b := b) e.hom rfl) (𝟙 D) (by
          rw [Category.comp_id, comma.map_π_assoc])).symm
  rw [Iso.refl_hom, Category.comp_id] at hα
  have w : α.hom ≫ rightKanExtensions.restriction D (e.hom ≫ i) =
      rightKanExtensions.restriction D i ≫ β.hom := by
    rw [← cancel_mono (rightKanExtendable _ _).ι, Category.assoc, Category.assoc,
      rightKanExtensions.restriction_ι, hβ, reassoc_of% hα,
      rightKanExtensions.restriction_ι_assoc, pre_map, NatTrans.comp_app, asIso_hom]
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (Arrow.isoMk α β w)).symm

end iso

/-- **The universal property of left Kan extensions along full subcategories.** Let `B` and `D` be
quasicategories and `A` the full subcategory of `B` on `P`. Restriction along the inclusion of `A`
is a trivial fibration from the full subcategory of `Fun(B, D)` on the left Kan extensions of their
restrictions to `A` to the full subcategory of `Fun(A, D)` on the maps that have a left Kan
extension. -/
theorem leftKanExtensions.rlp_restriction (D : SSet.{u}) [Quasicategory B] [Quasicategory D]
    (P : B _⦋0⦌ → Prop) :
    (monomorphisms SSet.{u}).rlp (restriction D (B.fullEnhancedSubcategory P).ι) := by
  rw [rlp_restriction_iff_op, ← fullEnhancedSubcategory.opIso_hom_ι, rlp_restriction_iso_comp_iff]
  exact rightKanExtensions.rlp_restriction _ _

end SSet
