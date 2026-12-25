module
public import Mathlib
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import Der3
@[expose] public section

open CategoryTheory Limits DerivedCategory Pretriangulated TauCeti

universe w₁ w₂ v₁ v₂ u₁ u₂
noncomputable section
namespace E1
variable {C₁ C₂ C₃ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  [HasKInjectiveResolutions C₁]
  [Category.{v₁} C₂] [Abelian C₂] [HasDerivedCategory.{w₁} C₂] [HasKInjectiveResolutions C₂]
  [Category.{v₁} C₃] [Abelian C₃] [HasDerivedCategory.{w₁} C₃] [HasKInjectiveResolutions C₃]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

/-- `F` preserves K-injective complexes -/
abbrev PresKInj (F : C₁ ⥤ C₂) [F.Additive] : Prop := ∀ I : CochainComplex C₁ ℤ, I.IsKInjective →
  CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)

/-- the edge map `RG (F K) ⟶ R(F ⋙ G) K` -/
def edgeh (F : C₁ ⥤ C₂) [F.Additive] (G : C₂ ⥤ D) [G.Additive] (hF : PresKInj F) :
    F.mapHomotopyCategory (.up ℤ) ⋙ Qh ⋙ G.rightDerivedFunctor ⟶
      Qh ⋙ (F ⋙ G).rightDerivedFunctor :=
  Functor.whiskerRight F.rightDerivedFunctorUnith G.rightDerivedFunctor ≫
    Functor.whiskerLeft Qh (F.rightDerivedFunctorCompIso G hF).inv

/-- characterization of the edge map -/
theorem unith_comp_edgeh (F : C₁ ⥤ C₂) [F.Additive] (G : C₂ ⥤ D) [G.Additive] (hF : PresKInj F)
    (K : HomotopyCategory C₁ (.up ℤ)) :
    G.rightDerivedFunctorUnith.app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫ (edgeh F G hF).app K =
      Qh.map ((F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K) ≫
        (F ⋙ G).rightDerivedFunctorUnith.app K := by
  have h := F.comp_rightDerivedFunctorCompIso_hom_app G hF K
  rw [← cancel_mono ((F.rightDerivedFunctorCompIso G hF).hom.app (Qh.obj K)), Category.assoc,
    Category.assoc, h, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  refine congrArg (G.rightDerivedFunctorUnith.app _ ≫ ·) ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id_app _ _)).trans (Category.comp_id _))

/-- Natural transformations to a functor factoring over the derived category agree if they agree on
K-injective complexes. -/
theorem natTrans_ext_of_isKInjective {A : HomotopyCategory C₁ (.up ℤ) ⥤ DerivedCategory D}
    {R : DerivedCategory C₁ ⥤ DerivedCategory D} {N₁ N₂ : A ⟶ Qh ⋙ R}
    (h : ∀ I : HomotopyCategory C₁ (.up ℤ), CochainComplex.IsKInjective I.as →
      N₁.app I = N₂.app I) : N₁ = N₂ := by
  ext K
  have hI : CochainComplex.IsKInjective ((kInjectiveReplacement C₁).obj (Qh.obj K)).as :=
    inferInstance
  let α := (kInjectiveReplacementAdjunction C₁).unit.app K
  have hα : IsIso (Qh.map α) := inferInstance
  have : IsIso ((Qh ⋙ R).map α) := inferInstanceAs (IsIso (R.map (Qh.map α)))
  rw [← cancel_mono ((Qh ⋙ R).map α)]
  exact (N₁.naturality α).symm.trans
    ((congrArg _ (h _ hI)).trans (N₂.naturality α))

/-- the edge map is natural in the second functor -/
theorem edgeh_naturality_right (F : C₁ ⥤ C₂) [F.Additive] {G G' : C₂ ⥤ D} [G.Additive]
    [G'.Additive] (β : G ⟶ G') (hF : PresKInj F) :
    edgeh F G hF ≫ Functor.whiskerLeft Qh
        (NatTrans.rightDerivedFunctor (Functor.whiskerLeft F β)) =
      Functor.whiskerLeft (F.mapHomotopyCategory (.up ℤ))
        (Functor.whiskerLeft Qh (NatTrans.rightDerivedFunctor β)) ≫ edgeh F G' hF := by
  refine natTrans_ext_of_isKInjective fun I hI ↦ ?_
  have : CochainComplex.IsKInjective ((F.mapHomotopyCategory (.up ℤ)).obj I).as := hF _ hI
  rw [← cancel_epi (G.rightDerivedFunctorUnith.app ((F.mapHomotopyCategory (.up ℤ)).obj I))]
  have e1 := unith_comp_edgeh F G hF I
  have e2 := unith_comp_edgeh F G' hF I
  have e3 := congr_app (NatTrans.rightDerivedFunctor_fach β) ((F.mapHomotopyCategory (.up ℤ)).obj I)
  have e4 := congr_app (NatTrans.rightDerivedFunctor_fach (Functor.whiskerLeft F β)) I
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at e3 e4 ⊢
  rw [reassoc_of% e1, reassoc_of% e3, e2, e4, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  refine congrArg (Qh.map · ≫ _) ?_
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective I
  refine (HomotopyCategory.quotient _ _).congr_map ?_
  ext n
  simp
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- the isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` is natural in `G` -/
theorem rightDerivedFunctorCompIso_inv_naturality_right (F : C₁ ⥤ C₂) [F.Additive] {G G' : C₂ ⥤ D}
    [G.Additive] [G'.Additive] (β : G ⟶ G') (hF : PresKInj F) :
    (F.rightDerivedFunctorCompIso G hF).inv ≫
        NatTrans.rightDerivedFunctor (Functor.whiskerLeft F β) =
      Functor.whiskerLeft F.rightDerivedFunctor (NatTrans.rightDerivedFunctor β) ≫
        (F.rightDerivedFunctorCompIso G' hF).inv := by
  have key (I : HomotopyCategory C₁ (.up ℤ)) (hI : CochainComplex.IsKInjective I.as) :
      ((F.rightDerivedFunctorCompIso G hF).inv ≫
        NatTrans.rightDerivedFunctor (Functor.whiskerLeft F β)).app (Qh.obj I) =
      (Functor.whiskerLeft F.rightDerivedFunctor (NatTrans.rightDerivedFunctor β) ≫
        (F.rightDerivedFunctorCompIso G' hF).inv).app (Qh.obj I) := by
    have h := congr_app (edgeh_naturality_right F β hF) I
    have hn := (NatTrans.rightDerivedFunctor β).naturality (F.rightDerivedFunctorUnith.app I)
    rw [← cancel_epi (G.rightDerivedFunctor.map (F.rightDerivedFunctorUnith.app I))]
    simp only [edgeh, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.assoc] at h ⊢
    exact h.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hn.symm).trans (Category.assoc _ _ _)))
  ext X
  let e := (kInjectiveReplacementAdjunction C₁).counit.app X
  have he : IsIso e := inferInstance
  have := Functor.map_isIso (F.rightDerivedFunctor ⋙ G.rightDerivedFunctor) e
  rw [← cancel_epi ((F.rightDerivedFunctor ⋙ G.rightDerivedFunctor).map e)]
  exact (NatTrans.naturality _ e).trans ((congrArg (· ≫ _)
    (key ((kInjectiveReplacement C₁).obj X) inferInstance)).trans (NatTrans.naturality _ e).symm)

/-- functoriality of the edge map -/
theorem edgeh_comp (a : C₁ ⥤ C₂) [a.Additive] (b : C₂ ⥤ C₃) [b.Additive] (G : C₃ ⥤ D) [G.Additive]
    (ha : PresKInj a) (hb : PresKInj b) (hab : PresKInj (a ⋙ b))
    (K : HomotopyCategory C₁ (.up ℤ)) :
    (edgeh b G hb).app ((a.mapHomotopyCategory (.up ℤ)).obj K) ≫ (edgeh a (b ⋙ G) ha).app K =
      G.rightDerivedFunctor.map (Qh.map
        ((a.mapHomotopyCategoryCompIso (Iso.refl (a ⋙ b)) (.up ℤ)).hom.app K)) ≫
          (edgeh (a ⋙ b) G hab).app K := by
  have key (I : HomotopyCategory C₁ (.up ℤ)) (hI : CochainComplex.IsKInjective I.as) :
      (edgeh b G hb).app ((a.mapHomotopyCategory (.up ℤ)).obj I) ≫ (edgeh a (b ⋙ G) ha).app I =
      G.rightDerivedFunctor.map (Qh.map
        ((a.mapHomotopyCategoryCompIso (Iso.refl (a ⋙ b)) (.up ℤ)).hom.app I)) ≫
          (edgeh (a ⋙ b) G hab).app I := by
    have h1 : CochainComplex.IsKInjective
        ((b.mapHomotopyCategory (.up ℤ)).obj ((a.mapHomotopyCategory (.up ℤ)).obj I)).as :=
      hb _ (ha _ hI)
    rw [← cancel_epi (G.rightDerivedFunctorUnith.app
      ((b.mapHomotopyCategory (.up ℤ)).obj ((a.mapHomotopyCategory (.up ℤ)).obj I)))]
    have e1 := unith_comp_edgeh b G hb ((a.mapHomotopyCategory (.up ℤ)).obj I)
    have e2 := unith_comp_edgeh a (b ⋙ G) ha I
    have e3 := unith_comp_edgeh (a ⋙ b) G hab I
    have e4 := G.rightDerivedFunctorUnith.naturality
      ((a.mapHomotopyCategoryCompIso (Iso.refl (a ⋙ b)) (.up ℤ)).hom.app I)
    have e5 : (b.mapHomotopyCategoryCompIso (Iso.refl (b ⋙ G)) (.up ℤ)).hom.app
          ((a.mapHomotopyCategory (.up ℤ)).obj I) ≫
        (a.mapHomotopyCategoryCompIso (Iso.refl (a ⋙ b ⋙ G)) (.up ℤ)).hom.app I =
      (G.mapHomotopyCategory (.up ℤ)).map
        ((a.mapHomotopyCategoryCompIso (Iso.refl (a ⋙ b)) (.up ℤ)).hom.app I) ≫
        ((a ⋙ b).mapHomotopyCategoryCompIso (Iso.refl ((a ⋙ b) ⋙ G)) (.up ℤ)).hom.app I := by
      obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective I
      refine (HomotopyCategory.quotient _ _).congr_map ?_
      ext n
      simp
      exact congrArg (· ≫ 𝟙 _) (G.map_id _).symm
    calc _ = Qh.map ((b.mapHomotopyCategoryCompIso (Iso.refl (b ⋙ G)) (.up ℤ)).hom.app
          ((a.mapHomotopyCategory (.up ℤ)).obj I)) ≫
          (b ⋙ G).rightDerivedFunctorUnith.app ((a.mapHomotopyCategory (.up ℤ)).obj I) ≫
            (edgeh a (b ⋙ G) ha).app I := by
          rw [← Category.assoc, e1, Category.assoc]
      _ = Qh.map ((b.mapHomotopyCategoryCompIso (Iso.refl (b ⋙ G)) (.up ℤ)).hom.app
          ((a.mapHomotopyCategory (.up ℤ)).obj I) ≫
          (a.mapHomotopyCategoryCompIso (Iso.refl (a ⋙ b ⋙ G)) (.up ℤ)).hom.app I) ≫
            (a ⋙ b ⋙ G).rightDerivedFunctorUnith.app I := by
          rw [Functor.map_comp, Category.assoc]; exact congrArg _ e2
      _ = _ := by
          rw [e5, Functor.map_comp, Category.assoc]
          exact (congrArg _ e3.symm).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) e4).trans (Category.assoc _ _ _)))
  exact congr_app (natTrans_ext_of_isKInjective
    (N₁ := Functor.whiskerLeft (a.mapHomotopyCategory (.up ℤ)) (edgeh b G hb) ≫
      edgeh a (b ⋙ G) ha)
    (N₂ := Functor.whiskerRight (a.mapHomotopyCategoryCompIso (Iso.refl (a ⋙ b)) (.up ℤ)).hom
      (Qh ⋙ G.rightDerivedFunctor) ≫ edgeh (a ⋙ b) G hab) key) K
end E1
#print axioms E1.unith_comp_edgeh
#print axioms E1.edgeh_comp
#print axioms E1.edgeh_naturality_right
#print axioms E1.rightDerivedFunctorCompIso_inv_naturality_right
