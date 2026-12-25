module
public import Mathlib
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
import TauCeti.CategoryTheory.Shift.CommShift
@[expose] public section
open CategoryTheory DerivedCategory
noncomputable section
universe w w' v v' u u'

namespace CategoryTheory.NatTrans

section
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The transformation of homotopy categories induced by a natural transformation commutes with
the shift. -/
instance mapHomotopyCategory_commShift (α : F ⟶ G) :
    NatTrans.CommShift (NatTrans.mapHomotopyCategory α (.up ℤ)) ℤ := by
  have h : Functor.whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
      (NatTrans.mapHomotopyCategory α (.up ℤ)) =
        (F.mapHomotopyCategoryFactors (.up ℤ)).hom ≫
          Functor.whiskerRight (NatTrans.mapHomologicalComplex α (.up ℤ))
            (HomotopyCategory.quotient D (.up ℤ)) ≫
          (G.mapHomotopyCategoryFactors (.up ℤ)).inv := by
    ext K
    simp only [comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.mapHomotopyCategoryFactors]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have : NatTrans.CommShift (Functor.whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
      (NatTrans.mapHomotopyCategory α (.up ℤ))) ℤ := by
    rw [h]; infer_instance
  exact TauCeti.natTrans_commShift_of_whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
end

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [TauCeti.HasKInjectiveResolutions C]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The natural transformation of right derived functors induced by `α`. -/
def rightDerivedFunctor (α : F ⟶ G) : F.rightDerivedFunctor ⟶ G.rightDerivedFunctor :=
  Functor.rightDerivedNatTrans _ _ F.rightDerivedFunctorUnith G.rightDerivedFunctorUnith
    (HomotopyCategory.quasiIso C (.up ℤ))
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory α (.up ℤ)) Qh)

lemma rightDerivedFunctor_fach (α : F ⟶ G) :
    F.rightDerivedFunctorUnith ≫ Functor.whiskerLeft Qh α.rightDerivedFunctor =
      Functor.whiskerRight (NatTrans.mapHomotopyCategory α (.up ℤ)) Qh ≫
        G.rightDerivedFunctorUnith :=
  Functor.rightDerivedNatTrans_fac _ _ _ _ _ _

instance rightDerivedFunctor_commShift (α : F ⟶ G) :
    NatTrans.CommShift α.rightDerivedFunctor ℤ :=
  .of_isRightDerivedFunctor F.rightDerivedFunctorUnith
    G.rightDerivedFunctorUnith (Functor.whiskerRight (NatTrans.mapHomotopyCategory α (.up ℤ)) Qh)
    (HomotopyCategory.quasiIso C (.up ℤ)) (rightDerivedFunctor_fach α)

/-- On the complex `N` in degree `0` -/
lemma rightDerivedFunctorSingleUnit_app_rightDerivedFunctor_app (α : F ⟶ G) (N : C) :
    (F.rightDerivedFunctorSingleUnit 0).app N ≫
        α.rightDerivedFunctor.app ((singleFunctor C 0).obj N) =
      (singleFunctor D 0).map (α.app N) ≫ (G.rightDerivedFunctorSingleUnit 0).app N := by
  have h₁ := congr_app α.rightDerivedFunctor_fach ((HomotopyCategory.quotient C (.up ℤ)).obj
      ((CochainComplex.singleFunctor C 0).obj N))
  dsimp only [comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h₁
  have h₂ : Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map ((F.mapCochainComplexSingleFunctor 0).inv.app N)) ≫
      Qh.map ((NatTrans.mapHomotopyCategory α (.up ℤ)).app ((HomotopyCategory.quotient C (.up ℤ)).obj
      ((CochainComplex.singleFunctor C 0).obj N))) =
      Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map ((CochainComplex.singleFunctor D 0).map (α.app N))) ≫
        Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map ((G.mapCochainComplexSingleFunctor 0).inv.app N)) := by
    have h : (F.mapCochainComplexSingleFunctor 0).inv.app N ≫
        (NatTrans.mapHomologicalComplex α (.up ℤ)).app ((CochainComplex.singleFunctor C 0).obj N) =
        (CochainComplex.singleFunctor D 0).map (α.app N) ≫
          (G.mapCochainComplexSingleFunctor 0).inv.app N := by
      ext n
      by_cases hn : n = 0
      · subst hn
        have h := HomologicalComplex.single_map_f_self (.up ℤ) (0 : ℤ) (α.app N)
        simp only [Functor.mapCochainComplexSingleFunctor, comp_app, HomologicalComplex.comp_f,
          HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
          mapHomologicalComplex_app_f, Category.assoc]
        refine Eq.trans ?_ (h =≫ _).symm
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact congrArg (_ ≫ ·) (α.naturality _)
      · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_src _ _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg Qh.map (((HomotopyCategory.quotient D (.up ℤ)).map_comp _ _).symm.trans
      ((congrArg _ h).trans ((HomotopyCategory.quotient D (.up ℤ)).map_comp _ _)))
  rw [Functor.rightDerivedFunctorSingleUnit_app, Functor.rightDerivedFunctorSingleUnit_app]
  simp only [Category.assoc]
  rw [α.rightDerivedFunctor.naturality, reassoc_of% h₁, reassoc_of% h₂]
  have h₃ := (quotientCompQhIso D).inv.naturality ((CochainComplex.singleFunctor D 0).map (α.app N))
  have h₄ := (singleFunctorIsoCompQ D 0).hom.naturality (α.app N)
  have h₅ := h₄ =≫ (quotientCompQhIso D).inv.app _
  have h₆ := (h₅.trans (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) h₃)
  let r := Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
      ((G.mapCochainComplexSingleFunctor 0).inv.app N)) ≫
    G.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient C (.up ℤ)).obj
      ((CochainComplex.singleFunctor C 0).obj N)) ≫
    G.rightDerivedFunctor.map ((quotientCompQhIso C).hom.app
      ((CochainComplex.singleFunctor C 0).obj N) ≫ (singleFunctorIsoCompQ C 0).inv.app N)
  have h₇ := h₆ =≫ r
  simp only [Category.assoc] at h₇
  exact h₇.symm

#print axioms rightDerivedFunctor_commShift
#print axioms rightDerivedFunctorSingleUnit_app_rightDerivedFunctor_app
end CategoryTheory.NatTrans
