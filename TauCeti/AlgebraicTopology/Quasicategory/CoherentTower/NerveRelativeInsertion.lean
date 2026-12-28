/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.NerveInsertion
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.NerveUnder
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.CategoryTheory.TowerSection.RelativeInsertion

/-!
# Relative insertion on coherent sections of towers of nerves

The evaluation map on the simplicial coslice under a section admits a fully faithful
left adjoint when each restriction preserves the pushouts along the corresponding
counit used to extend objects under that section. This is a version of the relative
embedding in Scholze, *Geometry and Higher Category Theory*, Proposition 6.2, for
towers of nerves of ordinary small categories.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial

namespace CategoryTheory.nerve

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (x : C) (F : C ⥤ D)

/-- Passing to the coslice of a nerve commutes with postcomposition. -/
@[reassoc]
lemma cosliceIso_hom_map
    (h : 𝟙 Δ[0] ≫ (const (nerveEquiv.symm x) : Δ[0] ⟶ nerve C) ≫ nerveMap F =
      const (nerveEquiv.symm (F.obj x))) :
    (cosliceIso x).hom ≫ coslice.map (𝟙 _) (nerveMap F) h =
      nerveMap (Under.post (X := x) F) ≫ (cosliceIso (F.obj x)).hom := by
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  apply coslice.objEquiv.injective
  apply Subtype.ext
  erw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, coslice.objEquiv_map_app_coe,
    join.map_id, Category.id_comp, objEquiv_cosliceIso_hom_app_coe,
    objEquiv_cosliceIso_hom_app_coe, Category.assoc, SSet.yonedaEquiv_symm_comp,
    ComposableArrows.underEquiv_symm_apply_coe, ComposableArrows.underEquiv_symm_apply_coe]
  congr 2
  exact F.mapComposableArrows_obj_precomp (s ⋙ Under.forget x) (s.obj 0).hom

end CategoryTheory.nerve

namespace CategoryTheory.TowerSection

open Limits

variable {C : ℕ → Type u} [∀ n, SmallCategory (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (A : TowerSection R)

/-- The evaluation on the coslice obtained by evaluating coherent sections. -/
noncomputable def cosliceEvaluation (k : ℕ) :
    coslice (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections) ⟶
      coslice (const (nerveEquiv.symm (A.obj k)) : Δ[0] ⟶ nerve (C k)) :=
  coslice.map (𝟙 _) ((nerveDiagram R).ev k) (by
    erw [Category.id_comp, const_comp, nerveVertex_ev])

/-- Under the relative nerve comparison, evaluation of the coslice is evaluation
of the coherent tower of under categories. -/
@[reassoc]
lemma nerveUnderIso_hom_cosliceEvaluation (k : ℕ) :
    A.nerveUnderIso.hom ≫ A.cosliceEvaluation k =
      (nerveDiagram (C := fun n ↦ Under (A.obj n)) A.underTransition).ev k ≫
        (nerve.cosliceIso (A.obj k)).hom := by
  have h : 𝟙 Δ[0] ≫ (const (nerveEquiv.symm A) : Δ[0] ⟶ nerve (TowerSection R)) ≫
      nerveMap (evaluation R k) = const (nerveEquiv.symm ((evaluation R k).obj A)) := by
    erw [Category.id_comp, const_comp, nerveMap_app_nerveEquiv_symm]
  simp only [nerveUnderIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    cosliceEvaluation]
  erw [coslice.map_comp_map_eq _ _ (Category.id_comp _) (nerveComparison_ev R k) h,
    nerve.cosliceIso_hom_map A (evaluation R k) h]
  exact nerveIso_inv_nerveMap_evaluation_assoc
    (C := fun k ↦ Under (A.obj k)) A.underTransition k (nerve.cosliceIso (A.obj k)).hom

variable (adj : ∀ n, L n ⊣ R n) [∀ n, HasPushouts (C (n + 1))]
  [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  [∀ n (X : Under ((R n).obj (A.obj (n + 1)))),
    PreservesColimit (span ((L n).map X.hom) ((adj n).counit.app (A.obj (n + 1)))) (R n)]

/-- Insert a relative object by extending in the tower of under categories. -/
noncomputable def nerveRelativeInsertAt (k : ℕ) :
    coslice (const (nerveEquiv.symm (A.obj k)) : Δ[0] ⟶ nerve (C k)) ⟶
      coslice (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections) :=
  (nerve.cosliceIso (A.obj k)).inv ≫
    nerveInsertAt (C := fun n ↦ Under (A.obj n)) (A.underAdjunction adj) k ≫ A.nerveUnderIso.hom

instance (k : ℕ) : IsFullyFaithful (A.nerveRelativeInsertAt adj k) := by
  unfold nerveRelativeInsertAt
  infer_instance

/-- Relative insertion is left adjoint to the actual evaluation on simplicial coslices. -/
noncomputable def nerveRelativeInsertAtAdjunction (k : ℕ) :
    Bicategory.Adjunction
      (ObjectProperty.homMk (A.nerveRelativeInsertAt adj k) :
        (⟨coslice (const (nerveEquiv.symm (A.obj k)) : Δ[0] ⟶ nerve (C k)), inferInstance⟩ :
          QCat.{u}) ⟶
        ⟨coslice (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections), inferInstance⟩)
      (ObjectProperty.homMk (A.cosliceEvaluation k)) := by
  let a := QCat.adjunctionOfIso (nerve.cosliceIso (A.obj k)).symm
  let b := nerveInsertAtAdjunction (C := fun n ↦ Under (A.obj n)) (A.underAdjunction adj) k
  let c := QCat.adjunctionOfIso A.nerveUnderIso
  refine (a.comp (b.comp c)).ofEq rfl (ObjectProperty.hom_ext _ ?_)
  exact (Iso.inv_comp_eq A.nerveUnderIso).mpr (A.nerveUnderIso_hom_cosliceEvaluation k).symm

end CategoryTheory.TowerSection
