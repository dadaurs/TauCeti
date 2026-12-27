/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.AdjunctionConjugate
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
import TauCeti.Algebra.Homology.Monoidal.Tensor.MapHom

/-!
# Tensoring with a flat object and the derived tensor product

Let `N` be an object of an abelian monoidal category such that `N ⊗ -` is exact. The functor on the
unbounded derived category induced by `N ⊗ -` commutes with derived tensor products in the other
variable: `(N ⊗ X) ⊗ᴸ Y ≅ N ⊗ (X ⊗ᴸ Y)`. The isomorphism is compatible with the endomorphisms of `N`
(`TauCeti.exists_iso_derivedTensor_mapDerivedCategory_tensorLeft`).

If the internal Hom out of `N` is exact too, then an endomorphism `f` of `N` induces an endomorphism
of the derived functor of the internal Hom out of `N`. The complexes `Z` at which it is invertible
are preserved by the right adjoint of `- ⊗ᴸ Y`, that is, by the derived internal Hom out of `Y`
(`TauCeti.isIso_mapDerivedCategory_pre_app_obj`).
-/

public section

open CategoryTheory Limits MonoidalCategory DerivedCategory

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The associator, as a transformation `(N ⊗ X) ⊗ Y ⟶ N ⊗ (X ⊗ Y)` of bifunctors. -/
@[simps]
private def associatorNatTrans (N : C) :
    (((Functor.whiskeringLeft₂ C).obj (tensorLeft N)).obj (𝟭 C)).obj (curriedTensor C) ⟶
      curriedTensor C ⋙ (Functor.whiskeringRight _ _ _).obj (tensorLeft N) where
  app X := { app Y := (α_ N X Y).hom }

private instance (N X Y : C) : IsIso (((associatorNatTrans N).app X).app Y) :=
  inferInstanceAs (IsIso (α_ N X Y).hom)

variable [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory C]
  (N : C) [PreservesFiniteLimits (tensorLeft N)] [PreservesFiniteColimits (tensorLeft N)]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) (tensorLeft N)]

/-- The compatibility of `N ⊗ -` with derived tensor products, on localized complexes. -/
private lemma exists_iso_Q_obj (K P : CochainComplex C ℤ) [P.IsKFlat] :
    ∃ e : ((derivedTensor C).obj ((tensorLeft N).mapDerivedCategory.obj (Q.obj K))).obj (Q.obj P) ≅
        (tensorLeft N).mapDerivedCategory.obj (((derivedTensor C).obj (Q.obj K)).obj (Q.obj P)),
      ∀ f : N ⟶ N,
        ((derivedTensor C).map ((NatTrans.mapDerivedCategory ((curriedTensor C).map f)).app
            (Q.obj K))).app (Q.obj P) ≫ e.hom =
          e.hom ≫ (NatTrans.mapDerivedCategory ((curriedTensor C).map f)).app _ := by
  let μ := associatorNatTrans N
  let F := tensorLeft N
  let a : (F.mapHomologicalComplex (.up ℤ)).obj K ⊗ P ≅
      (F.mapHomologicalComplex (.up ℤ)).obj (K ⊗ P) := asIso (NatTrans.mapCochainTensorApp μ K P)
  refine ⟨((derivedTensor C).mapIso (F.mapDerivedCategoryFactors.app K)).app (Q.obj P) ≪≫
    CochainComplex.derivedTensorKFlatRightIso _ P ≪≫ Q.mapIso a ≪≫
    (F.mapDerivedCategoryFactors.app (K ⊗ P)).symm ≪≫
    F.mapDerivedCategory.mapIso (CochainComplex.derivedTensorKFlatRightIso K P).symm, fun f ↦ ?_⟩
  let φ := (curriedTensor C).map f
  let ψ := NatTrans.mapHomologicalComplex φ (.up ℤ)
  -- The square of `φ` with each of the isomorphisms in the composite commutes.
  have h₁ : CommSq (((derivedTensor C).map (F.mapDerivedCategoryFactors.hom.app K)).app (Q.obj P))
      (((derivedTensor C).map ((NatTrans.mapDerivedCategory φ).app (Q.obj K))).app (Q.obj P))
      (((derivedTensor C).map (Q.map (ψ.app K))).app (Q.obj P))
      (((derivedTensor C).map (F.mapDerivedCategoryFactors.hom.app K)).app (Q.obj P)) := ⟨by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      NatTrans.mapDerivedCategory_app_Q_obj]
    simp [F, ψ, φ]⟩
  have h₂ : CommSq (CochainComplex.derivedTensorKFlatRightIso _ P).hom
      (((derivedTensor C).map (Q.map (ψ.app K))).app (Q.obj P)) (Q.map (ψ.app K ▷ P))
      (CochainComplex.derivedTensorKFlatRightIso _ P).hom := ⟨by
    simpa using (derivedTensorCounit_naturality (ψ.app K) (𝟙 P)).symm⟩
  have h₃ : CommSq (Q.map a.hom) (Q.map (ψ.app K ▷ P)) (Q.map (ψ.app (K ⊗ P))) (Q.map a.hom) := ⟨by
    rw [← Q.map_comp, ← Q.map_comp]
    exact congrArg Q.map (NatTrans.mapCochainTensorApp_comp_of_comm μ μ φ φ
      (fun X Y ↦ by simp [μ, φ]) K P).symm⟩
  have h₄ : CommSq (F.mapDerivedCategoryFactors.inv.app (K ⊗ P)) (Q.map (ψ.app (K ⊗ P)))
      ((NatTrans.mapDerivedCategory φ).app (Q.obj (K ⊗ P)))
      (F.mapDerivedCategoryFactors.inv.app (K ⊗ P)) := ⟨by
    rw [NatTrans.mapDerivedCategory_app_Q_obj]
    simp [F, ψ, φ]⟩
  have h₅ : CommSq (F.mapDerivedCategory.map (CochainComplex.derivedTensorKFlatRightIso K P).inv)
      ((NatTrans.mapDerivedCategory φ).app (Q.obj (K ⊗ P))) ((NatTrans.mapDerivedCategory φ).app _)
      (F.mapDerivedCategory.map (CochainComplex.derivedTensorKFlatRightIso K P).inv) :=
    ⟨(NatTrans.mapDerivedCategory φ).naturality _⟩
  exact (h₁.horiz_comp (h₂.horiz_comp (h₃.horiz_comp (h₄.horiz_comp h₅)))).w.symm

/-- **Tensoring with a flat object commutes with derived tensor products.** If `N ⊗ -` is exact, then
`(N ⊗ X) ⊗ᴸ Y` is isomorphic to `N ⊗ (X ⊗ᴸ Y)`, compatibly with the endomorphisms of `N`. -/
theorem exists_iso_derivedTensor_mapDerivedCategory_tensorLeft (X Y : DerivedCategory C) :
    ∃ e : ((derivedTensor C).obj ((tensorLeft N).mapDerivedCategory.obj X)).obj Y ≅
        (tensorLeft N).mapDerivedCategory.obj (((derivedTensor C).obj X).obj Y),
      ∀ f : N ⟶ N,
        ((derivedTensor C).map ((NatTrans.mapDerivedCategory ((curriedTensor C).map f)).app X)).app
            Y ≫ e.hom =
          e.hom ≫ (NatTrans.mapDerivedCategory ((curriedTensor C).map f)).app _ := by
  obtain ⟨P, _, ⟨eP⟩⟩ := Y.exists_isKFlat_Q_obj_iso
  let K := Q.objPreimage X
  let eK : Q.obj K ≅ X := Q.objObjPreimageIso X
  obtain ⟨e, he⟩ := exists_iso_Q_obj N K P
  let F := (tensorLeft N).mapDerivedCategory
  let T := derivedTensor C
  refine ⟨(T.mapIso (F.mapIso eK.symm)).app Y ≪≫ (T.obj _).mapIso eP.symm ≪≫ e ≪≫
    F.mapIso ((T.obj _).mapIso eP) ≪≫ F.mapIso ((T.mapIso eK).app Y), fun f ↦ ?_⟩
  let φ := NatTrans.mapDerivedCategory ((curriedTensor C).map f)
  have h₁ : CommSq ((T.map (F.map eK.inv)).app Y) ((T.map (φ.app X)).app Y)
      ((T.map (φ.app (Q.obj K))).app Y) ((T.map (F.map eK.inv)).app Y) := ⟨by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← T.map_comp, ← T.map_comp]
    exact congrArg (fun a ↦ (T.map a).app Y) (φ.naturality eK.inv)⟩
  have h₂ : CommSq ((T.obj _).map eP.inv) ((T.map (φ.app (Q.obj K))).app Y)
      ((T.map (φ.app (Q.obj K))).app (Q.obj P)) ((T.obj _).map eP.inv) :=
    ⟨(T.map (φ.app (Q.obj K))).naturality eP.inv⟩
  exact (h₁.horiz_comp (h₂.horiz_comp ((CommSq.mk (he f).symm).horiz_comp
    ((CommSq.mk (φ.naturality ((T.obj _).map eP.hom))).horiz_comp
      (CommSq.mk (φ.naturality ((T.map eK.hom).app Y))))))).w.symm

variable {N} in
/-- Let `N ⊗ -` and the internal Hom out of `N` be exact, and let `f` be an endomorphism of `N`. If
the endomorphism of the derived internal Hom out of `N` induced by `f` is invertible at `Z`, then it
is invertible at the image of `Z` under every right adjoint of `- ⊗ᴸ Y`. -/
theorem isIso_mapDerivedCategory_pre_app_obj [MonoidalClosed C] [(ihom N).Additive]
    [PreservesFiniteLimits (ihom N)] [PreservesFiniteColimits (ihom N)] (f : N ⟶ N)
    {Y : DerivedCategory C} {H : DerivedCategory C ⥤ DerivedCategory C}
    (adj : (derivedTensor C).flip.obj Y ⊣ H) {Z : DerivedCategory C}
    (hZ : IsIso ((NatTrans.mapDerivedCategory (MonoidalClosed.pre f)).app Z)) :
    IsIso ((NatTrans.mapDerivedCategory (MonoidalClosed.pre f)).app (H.obj Z)) := by
  have h (W) := (ihom.adjunction N).isIso_mapDerivedCategory_conjugateEquiv_app_iff
    (ihom.adjunction N) ((curriedTensor C).map f) W
  refine (h (H.obj Z)).2 fun V ↦ ?_
  obtain ⟨e, he⟩ := exists_iso_derivedTensor_mapDerivedCategory_tensorLeft N V Y
  have hb := (h Z).1 hZ (((derivedTensor C).obj V).obj Y)
  have hc : (fun g : (tensorLeft N).mapDerivedCategory.obj V ⟶ H.obj Z ↦
      (NatTrans.mapDerivedCategory ((curriedTensor C).map f)).app V ≫ g) =
      adj.homEquiv _ Z ∘ e.homFromEquiv.symm ∘ (fun g : (tensorLeft N).mapDerivedCategory.obj
        (((derivedTensor C).obj V).obj Y) ⟶ Z ↦
          (NatTrans.mapDerivedCategory ((curriedTensor C).map f)).app _ ≫ g) ∘
            e.homFromEquiv ∘ (adj.homEquiv _ Z).symm := by
    ext g
    simp only [Function.comp_apply, Iso.homFromEquiv_apply, Iso.homFromEquiv_symm_apply]
    rw [← reassoc_of% he f, e.hom_inv_id_assoc]
    refine (Equiv.symm_apply_eq _).1 ?_
    exact adj.homEquiv_naturality_left_symm _ _
  rw [hc, Equiv.comp_bijective, Equiv.comp_bijective]
  exact hb.comp (e.homFromEquiv.bijective.comp (Equiv.bijective _))

end TauCeti
