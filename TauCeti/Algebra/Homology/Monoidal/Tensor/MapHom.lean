/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential

/-!
# Comparison maps for tensor products of cochain complexes

Let `F₁`, `F₂` and `F₃` be additive functors between monoidal categories, and let
`μ : F₁(X) ⊗ F₂(Y) ⟶ F₃(X ⊗ Y)` be a natural transformation. Applying `μ` to each summand gives a
natural morphism of complexes `F₁(K) ⊗ F₂(L) ⟶ F₃(K ⊗ L)` for unbounded cochain complexes `K` and
`L` (`CategoryTheory.NatTrans.mapCochainTensor`). Neither `μ` nor the result needs to be invertible.
The main examples are the tensorator of a lax monoidal functor, such as the inclusion of a
reflective subcategory, and the associator, where `F₁ = F₃ = N ⊗ -` and `F₂` is the identity.

If `μ` is invertible and `F₃` preserves the coproducts defining the total complex, then the
morphism of complexes is an isomorphism (`CategoryTheory.NatTrans.isIso_mapCochainTensorApp`).
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace CategoryTheory.NatTrans

section Naturality

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F₁ F₂ F₃ : C ⥤ D}
  (μ : (((Functor.whiskeringLeft₂ D).obj F₁).obj F₂).obj (curriedTensor D) ⟶
    curriedTensor C ⋙ (Functor.whiskeringRight _ _ _).obj F₃)

@[reassoc]
private lemma naturality_left_app {X X' : C} (f : X ⟶ X') (Y : C) :
    F₁.map f ▷ F₂.obj Y ≫ (μ.app X').app Y = (μ.app X).app Y ≫ F₃.map (f ▷ Y) :=
  congr_app (μ.naturality f) Y

@[reassoc]
private lemma naturality_right_app (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    F₁.obj X ◁ F₂.map g ≫ (μ.app X).app Y' = (μ.app X).app Y ≫ F₃.map (X ◁ g) :=
  (μ.app X).naturality g

end Naturality

noncomputable section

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
    curriedTensor C ⋙ (Functor.whiskeringRight _ _ _).obj F₃)

/-- The comparison `F₁(K) ⊗ F₂(L) ⟶ F₃(K ⊗ L)` in degree `n`, which applies `μ` to each summand. -/
def mapCochainTensorX (K L : CochainComplex C ℤ) (n : ℤ) :
    (((F₁.mapHomologicalComplex (.up ℤ)).obj K) ⊗
      ((F₂.mapHomologicalComplex (.up ℤ)).obj L)).X n ⟶ F₃.obj ((K ⊗ L).X n) :=
  mapBifunctorDesc fun p q h ↦ (μ.app (K.X p)).app (L.X q) ≫ F₃.map (ιTensorObj K L p q n h)

omit [F₃.Additive] in
/-- On the summand of index `(p, q)` the comparison is `μ`, followed by the image of the
inclusion. -/
@[reassoc (attr := simp)]
lemma ι_mapCochainTensorX (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    ιTensorObj ((F₁.mapHomologicalComplex (.up ℤ)).obj K)
        ((F₂.mapHomologicalComplex (.up ℤ)).obj L) p q n h ≫ mapCochainTensorX μ K L n =
      (μ.app (K.X p)).app (L.X q) ≫ F₃.map (ιTensorObj K L p q n h) :=
  ι_mapBifunctorDesc ..

private lemma mapCochainTensorX_comm (K L : CochainComplex C ℤ) (n : ℤ) :
    mapCochainTensorX μ K L n ≫ F₃.map ((K ⊗ L).d n (n + 1)) =
      (((F₁.mapHomologicalComplex (.up ℤ)).obj K) ⊗
        ((F₂.mapHomologicalComplex (.up ℤ)).obj L)).d n (n + 1) ≫
          mapCochainTensorX μ K L (n + 1) := by
  apply mapBifunctor.hom_ext
  intro p q h
  rw [ι_mapCochainTensorX_assoc, ← F₃.map_comp, ιTensorObj_tensor_d, ιTensorObj_tensor_d_assoc]
  simp only [F₃.map_add, F₃.map_units_smul, F₃.map_comp, Preadditive.comp_add,
    Linear.comp_units_smul, Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
    ι_mapCochainTensorX, Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_obj_X,
    naturality_left_app_assoc, naturality_right_app_assoc]

/-- The comparison `F₁(K) ⊗ F₂(L) ⟶ F₃(K ⊗ L)` of unbounded cochain complexes induced by a natural
transformation `F₁(X) ⊗ F₂(Y) ⟶ F₃(X ⊗ Y)`. -/
def mapCochainTensorApp (K L : CochainComplex C ℤ) :
    ((F₁.mapHomologicalComplex (.up ℤ)).obj K) ⊗ ((F₂.mapHomologicalComplex (.up ℤ)).obj L) ⟶
      (F₃.mapHomologicalComplex (.up ℤ)).obj (K ⊗ L) where
  f := mapCochainTensorX μ K L
  comm' i j hij := by
    obtain rfl : i + 1 = j := (ComplexShape.up_Rel _ _ _).mp hij
    exact mapCochainTensorX_comm μ K L i

/-- The degree-`n` component of the comparison of complexes. -/
@[simp]
lemma mapCochainTensorApp_f (K L : CochainComplex C ℤ) (n : ℤ) :
    (mapCochainTensorApp μ K L).f n = mapCochainTensorX μ K L n :=
  (rfl)

/-- The comparison of complexes is natural in both complexes. -/
@[reassoc]
lemma mapCochainTensorApp_naturality {K₁ K₂ L₁ L₂ : CochainComplex C ℤ}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) :
    ((F₁.mapHomologicalComplex (.up ℤ)).map f ⊗ₘ (F₂.mapHomologicalComplex (.up ℤ)).map g) ≫
        mapCochainTensorApp μ K₂ L₂ =
      mapCochainTensorApp μ K₁ L₁ ≫ (F₃.mapHomologicalComplex (.up ℤ)).map (f ⊗ₘ g) := by
  ext n
  apply mapBifunctor.hom_ext
  intro p q h
  simp only [comp_f, mapCochainTensorApp_f, Functor.mapHomologicalComplex_map_f, ι_tensorHom_f,
    ι_tensorHom_f_assoc, ι_mapCochainTensorX, ι_mapCochainTensorX_assoc, ← F₃.map_comp]
  rw [tensorHom_def, tensorHom_def, Category.assoc]
  refine (congrArg (_ ≫ ·) (naturality_right_app_assoc μ (K₂.X p) (g.f q) _)).trans ?_
  refine (naturality_left_app_assoc μ (f.f p) (L₁.X q) _).trans ?_
  simp only [← F₃.map_comp, Category.assoc]

/-- The comparison of complexes is natural in `μ` along transformations of the first functor and of
the target functor. -/
@[reassoc]
lemma mapCochainTensorApp_comp_of_comm {G₁ G₃ : C ⥤ D} [G₁.Additive] [G₃.Additive]
    (ν : (((Functor.whiskeringLeft₂ D).obj G₁).obj F₂).obj (curriedTensor D) ⟶
      curriedTensor C ⋙ (Functor.whiskeringRight _ _ _).obj G₃)
    (α : F₁ ⟶ G₁) (β : F₃ ⟶ G₃)
    (h : ∀ X Y, α.app X ▷ F₂.obj Y ≫ (ν.app X).app Y = (μ.app X).app Y ≫ β.app (X ⊗ Y))
    (K L : CochainComplex C ℤ) :
    (NatTrans.mapHomologicalComplex α (.up ℤ)).app K ▷ _ ≫ mapCochainTensorApp ν K L =
      mapCochainTensorApp μ K L ≫ (NatTrans.mapHomologicalComplex β (.up ℤ)).app (K ⊗ L) := by
  ext n
  apply mapBifunctor.hom_ext
  intro p q hpq
  simp only [comp_f, mapCochainTensorApp_f, NatTrans.mapHomologicalComplex_app_f,
    ι_whiskerRight_assoc, ι_mapCochainTensorX, ι_mapCochainTensorX_assoc]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (β.naturality (ιTensorObj K L p q n hpq)).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (h (K.X p) (L.X q)))
  exact (Category.assoc _ _ _).symm

section Iso

variable [∀ X Y, IsIso ((μ.app X).app Y)]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F₃]

/-- If `μ` is invertible and `F₃` preserves the coproducts defining the tensor product of complexes,
then the comparison of complexes is an isomorphism. -/
instance isIso_mapCochainTensorApp (K L : CochainComplex C ℤ) :
    IsIso (mapCochainTensorApp μ K L) := by
  have (n : ℤ) : IsIso ((mapCochainTensorApp μ K L).f n) := by
    let t := fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦ K.X pq.val.1 ⊗ L.X pq.val.2
    have : HasCoproduct t := K.hasCoproduct_diagonal L n
    let hc := isColimitOfHasCoproductOfPreservesColimit F₃ t
    let g : F₃.obj ((K ⊗ L).X n) ⟶ _ := Cofan.IsColimit.desc hc fun pq ↦
      inv ((μ.app (K.X pq.val.1)).app (L.X pq.val.2)) ≫
        ιTensorObj ((F₁.mapHomologicalComplex (.up ℤ)).obj K)
          ((F₂.mapHomologicalComplex (.up ℤ)).obj L) pq.val.1 pq.val.2 n pq.property
    have hg (p q : ℤ) (h : p + q = n) : F₃.map (ιTensorObj K L p q n h) ≫ g =
        inv ((μ.app (K.X p)).app (L.X q)) ≫
          ιTensorObj ((F₁.mapHomologicalComplex (.up ℤ)).obj K)
            ((F₂.mapHomologicalComplex (.up ℤ)).obj L) p q n h :=
      Cofan.IsColimit.fac hc _ ⟨(p, q), h⟩
    refine ⟨g, ?_, F₃.map_tensorObj_hom_ext fun p q h ↦ ?_⟩
    · apply mapBifunctor.hom_ext
      intro p q h
      rw [mapCochainTensorApp_f, ι_mapCochainTensorX_assoc, hg, IsIso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    · rw [reassoc_of% hg p q h, mapCochainTensorApp_f, ι_mapCochainTensorX,
        IsIso.inv_hom_id_assoc]
      exact (Category.comp_id _).symm
  exact Hom.isIso_of_components _

end Iso

variable [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The comparison `F₁(K) ⊗ F₂(L) ⟶ F₃(K ⊗ L)` as a natural transformation of bifunctors on
unbounded cochain complexes. -/
def mapCochainTensor :
    (((Functor.whiskeringLeft₂ (CochainComplex D ℤ)).obj (F₁.mapHomologicalComplex (.up ℤ))).obj
      (F₂.mapHomologicalComplex (.up ℤ))).obj (curriedTensor (CochainComplex D ℤ)) ⟶
    curriedTensor (CochainComplex C ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj (F₃.mapHomologicalComplex (.up ℤ)) where
  app K :=
    { app := mapCochainTensorApp μ K
      naturality _ _ g := by simpa using mapCochainTensorApp_naturality μ (𝟙 K) g }
  naturality _ _ f := by
    ext L : 2
    simpa using mapCochainTensorApp_naturality μ f (𝟙 L)

/-- The components of the comparison of bifunctors. -/
@[simp]
lemma mapCochainTensor_app_app (K L : CochainComplex C ℤ) :
    ((mapCochainTensor μ).app K).app L = mapCochainTensorApp μ K L :=
  (rfl)

end

end CategoryTheory.NatTrans
