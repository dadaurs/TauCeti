/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.Stalk
public import TauCeti.Algebra.Homology.Monoidal.Tensor.MapHom

/-!
# Comparison maps for tensor products of stalk complexes

A natural transformation `μ : F₁(X) ⊗ F₂(Y) ⟶ F₃(X ⊗ Y)` induces a comparison
`F₁(K) ⊗ F₂(L) ⟶ F₃(K ⊗ L)` of cochain complexes. For complexes `M[i]` and `N[j]` concentrated in
one degree, this comparison is `μ : F₁(M) ⊗ F₂(N) ⟶ F₃(M ⊗ N)`, placed in degree `i + j`
(`CategoryTheory.NatTrans.mapCochainTensorApp_single`).
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  [HasZeroObject C] [HasZeroObject D]
  [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ : GradedObject ℤ D, GradedObject.HasTensor X₁ X₂]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  (μ : (((Functor.whiskeringLeft₂ D).obj F₁).obj F₂).obj (curriedTensor D) ⟶
    curriedTensor C ⋙ (Functor.whiskeringRight _ _ _).obj F₃) (M N : C) (i j : ℤ)

/-- On complexes concentrated in one degree, the comparison of tensor products of complexes is the
given transformation `F₁(M) ⊗ F₂(N) ⟶ F₃(M ⊗ N)`. -/
@[reassoc]
theorem mapCochainTensorApp_single :
    mapCochainTensorApp μ ((single C (.up ℤ) i).obj M) ((single C (.up ℤ) j).obj N) ≫
        (F₃.mapHomologicalComplex (.up ℤ)).map
          ((curriedTensor C).mapBifunctorSingleIso M N i j).hom ≫
        (singleMapHomologicalComplex F₃ (.up ℤ) (i + j)).hom.app (M ⊗ N) =
      ((singleMapHomologicalComplex F₁ (.up ℤ) i).hom.app M ⊗ₘ
          (singleMapHomologicalComplex F₂ (.up ℤ) j).hom.app N) ≫
        ((curriedTensor D).mapBifunctorSingleIso (F₁.obj M) (F₂.obj N) i j).hom ≫
          (single D (.up ℤ) (i + j)).map ((μ.app M).app N) := by
  ext n
  apply mapBifunctor.hom_ext
  intro p q h
  -- Only the summand of index `(i, j)` is nonzero.
  by_cases hp : p = i; swap
  · exact ((tensorRight _).map_isZero
      (F₁.map_isZero (isZero_single_obj_X _ i M p hp))).eq_of_src _ _
  by_cases hq : q = j; swap
  · exact ((tensorLeft _).map_isZero
      (F₂.map_isZero (isZero_single_obj_X _ j N q hq))).eq_of_src _ _
  subst hp hq
  obtain rfl : p + q = n := h
  simp only [comp_f, mapCochainTensorApp_f, ι_tensorHom_f_assoc,
    ι_mapCochainTensorX_assoc, Functor.mapHomologicalComplex_map_f, ← F₃.map_comp_assoc]
  have e₁ := (curriedTensor C).ι_mapBifunctorSingleIso_hom_f M N p q
  have e₂ := (curriedTensor D).ι_mapBifunctorSingleIso_hom_f_assoc (F₁.obj M) (F₂.obj N) p q
    (((single D (.up ℤ) (p + q)).map ((μ.app M).app N)).f (p + q))
  refine (congrArg (fun a ↦ _ ≫ F₃.map a ≫ _) e₁).trans (Eq.trans ?_ (congrArg (_ ≫ ·) e₂.symm))
  rw [singleMapHomologicalComplex_hom_app_self, singleMapHomologicalComplex_hom_app_self,
    singleMapHomologicalComplex_hom_app_self, single_map_f_self]
  let a := (singleObjXSelf (.up ℤ) p M).hom
  let b := (singleObjXSelf (.up ℤ) q N).hom
  have h₁ (Y : C) : F₁.map a ▷ F₂.obj Y ≫ (μ.app M).app Y = (μ.app _).app Y ≫ F₃.map (a ▷ Y) :=
    congr_app (μ.naturality a) Y
  have h₂ : _ ◁ F₂.map b ≫ (μ.app M).app N = (μ.app M).app _ ≫ F₃.map (M ◁ b) :=
    (μ.app M).naturality b
  have h₃ : (μ.app _).app _ ≫ F₃.map (a ⊗ₘ b) = (F₁.map a ⊗ₘ F₂.map b) ≫ (μ.app M).app N := by
    rw [tensorHom_def, tensorHom_def, Category.assoc, h₂, F₃.map_comp]
    exact (reassoc_of% (h₁ _).symm) _
  simpa [← tensorHom_def_assoc, a, b] using h₃

end CategoryTheory.NatTrans
