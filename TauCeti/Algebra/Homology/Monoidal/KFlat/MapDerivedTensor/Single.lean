/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Single
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.MapHom
import TauCeti.Algebra.Homology.Monoidal.Tensor.MapHomSingle

/-!
# The comparison of derived tensor products on objects placed in one degree

Let `F` be an exact functor between abelian monoidal categories with derived tensor products, and
let `μ : F(X) ⊗ F(Y) ⟶ F(X ⊗ Y)` be a natural transformation, such as the tensorator of a lax
monoidal functor. It induces a comparison `F(X) ⊗ᴸ F(Y) ⟶ F(X ⊗ᴸ Y)` on derived categories. For
`X = M[i]` and `Y = N[j]`, this comparison is compatible with `μ` under the canonical maps from
derived to ordinary tensor products
(`CategoryTheory.Functor.mapDerivedTensorComparison_mapCochainTensor_single`).
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex TauCeti
open DerivedCategory MonoidalCategory

universe w₁ w₂

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C]
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]

namespace CategoryTheory.Functor

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (μ : (((whiskeringLeft₂ D).obj F).obj F).obj (curriedTensor D) ⟶
    curriedTensor C ⋙ (whiskeringRight _ _ _).obj F) (M N : C) (i j : ℤ)

/-- The comparison `F(M[i]) ⊗ᴸ F(N[j]) ⟶ F(M[i] ⊗ᴸ N[j])` is compatible with the transformation
`F(M) ⊗ F(N) ⟶ F(M ⊗ N)` placed in degree `i + j`. -/
theorem mapDerivedTensorComparison_mapCochainTensor_single :
    ((F.mapDerivedTensorComparison (NatTrans.mapCochainTensor μ)).app
        ((singleFunctor C i).obj M)).app ((singleFunctor C j).obj N) ≫
        F.mapDerivedCategory.map (derivedTensorSingle M N i j) ≫
          (F.mapDerivedCategorySingleFunctor (i + j)).hom.app (M ⊗ N) =
      ((derivedTensor D).map ((F.mapDerivedCategorySingleFunctor i).hom.app M)).app _ ≫
        ((derivedTensor D).obj _).map ((F.mapDerivedCategorySingleFunctor j).hom.app N) ≫
          derivedTensorSingle (F.obj M) (F.obj N) i j ≫
            (singleFunctor D (i + j)).map ((μ.app M).app N) := by
  let K := (single C (.up ℤ) i).obj M
  let L := (single C (.up ℤ) j).obj N
  -- The comparison of the functor `F` with the inclusion in degree `n`, on complexes and after
  -- localization.
  let s (n : ℤ) (X : C) := (singleMapHomologicalComplex F (.up ℤ) n).hom.app X
  have hs (n : ℤ) (X : C) : (F.mapDerivedCategorySingleFunctor n).hom.app X =
      F.mapDerivedCategoryFactors.hom.app ((single C (.up ℤ) n).obj X) ≫ Q.map (s n X) := by
    simp [mapDerivedCategorySingleFunctor_hom_app, s, singleFunctorIsoCompQ_hom_app,
      singleFunctorIsoCompQ_inv_app]
  let m := (curriedTensor C).mapBifunctorSingleIso M N i j
  let m' := (curriedTensor D).mapBifunctorSingleIso (F.obj M) (F.obj N) i j
  have h := F.mapDerivedTensorComparison_fac_app_app (NatTrans.mapCochainTensor μ) K L
  rw [NatTrans.mapCochainTensor_app_app] at h
  have h₁ : F.mapDerivedCategoryFactors.inv.app (K ⊗ L) ≫ F.mapDerivedCategory.map (Q.map m.hom) ≫
      F.mapDerivedCategoryFactors.hom.app _ = Q.map ((F.mapHomologicalComplex (.up ℤ)).map m.hom) :=
    (NatIso.naturality_1 F.mapDerivedCategoryFactors m.hom)
  have h₂ : Q.map (NatTrans.mapCochainTensorApp μ K L) ≫
      Q.map ((F.mapHomologicalComplex (.up ℤ)).map m.hom) ≫ Q.map (s (i + j) (M ⊗ N)) =
      Q.map (s i M ⊗ₘ s j N) ≫ Q.map m'.hom ≫
        Q.map ((single D (.up ℤ) (i + j)).map ((μ.app M).app N)) := by
    simp only [← Q.map_comp]
    exact congrArg Q.map (NatTrans.mapCochainTensorApp_single μ M N i j)
  have h₃ := derivedTensorCounit_naturality_assoc (s i M) (s j N) (Q.map m'.hom ≫
    Q.map ((single D (.up ℤ) (i + j)).map ((μ.app M).app N)))
  rw [derivedTensorSingle_eq, derivedTensorSingle_eq, Functor.map_comp, Category.assoc,
    tensorSingleIso_hom, tensorSingleIso_hom, hs, hs, hs,
    Category.assoc (((derivedTensorCounit D).app _).app _)]
  let T := derivedTensor D
  let r := ((derivedTensorCounit D).app ((single D (.up ℤ) i).obj (F.obj M))).app
    ((single D (.up ℤ) j).obj (F.obj N)) ≫ Q.map m'.hom ≫
      Q.map ((single D (.up ℤ) (i + j)).map ((μ.app M).app N))
  let u := F.mapDerivedCategoryFactors.hom.app K
  let v := F.mapDerivedCategoryFactors.hom.app L
  have h₄ : (T.map (u ≫ Q.map (s i M))).app _ ≫ (T.obj _).map (v ≫ Q.map (s j N)) ≫ r =
      (T.map u).app _ ≫ (T.obj _).map v ≫ (T.map (Q.map (s i M))).app _ ≫
        (T.obj _).map (Q.map (s j N)) ≫ r := by
    rw [T.map_comp, NatTrans.comp_app, Functor.map_comp, Category.assoc, Category.assoc,
      NatTrans.naturality_assoc]
  refine Eq.trans ?_ h₄.symm
  refine Eq.trans ?_ (congrArg (fun x ↦ (T.map u).app _ ≫ (T.obj _).map v ≫ x) h₃.symm)
  refine ((reassoc_of% h) _).trans ?_
  refine congrArg (fun x ↦ (T.map u).app _ ≫ (T.obj _).map v ≫
    ((derivedTensorCounit D).app _).app _ ≫ x) ?_
  refine Eq.trans ?_ h₂
  exact congrArg (Q.map (NatTrans.mapCochainTensorApp μ K L) ≫ ·) ((reassoc_of% h₁) _)

end CategoryTheory.Functor
