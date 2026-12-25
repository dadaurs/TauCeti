module

public import PI

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent ModuleCat
open scoped ChangeOfRings Pseudofunctor.StrongTrans

universe u v w

namespace TauCeti

variable {A B C : LocallyDiscrete CommRingCat.{u}}

open finiteProjectivePseudofunctor

/-- naturality -/
theorem tildeVectPull_naturality (f : A ⟶ B) {M N : finiteProjectivePseudofunctor.obj A}
    (g : M ⟶ N) :
    (tildeVect B).map ((finiteProjectivePseudofunctor.map f).toFunctor.map g) ≫
        (tildeVectPull f N).hom =
      (tildeVectPull f M).hom ≫
        (vectPseudofunctor.map (Spec.map f.as).op.toLoc).toFunctor.map ((tildeVect A).map g) :=
  tildeVect_hom_ext fun m ↦ by
    rw [vapp_comp, vapp_comp, vapp_tildeVect_map, linearMap_map_pull, vapp_tildeVectPull,
      vapp_tildeVectPull, vapp_map_vpull, vapp_tildeVect_map]

/-- law id -/
theorem tildeVectPull_mapId' (f : A ⟶ A) (hf : f = 𝟙 A)
    (h : (Spec.map f.as).op.toLoc = 𝟙 (LocallyDiscrete.mk (op (Spec A.as))))
    (M : finiteProjectivePseudofunctor.obj A) :
    (tildeVectPull f M).hom ≫
        (vectPseudofunctor.mapId' (Spec.map f.as).op.toLoc h).hom.toNatTrans.app
          ((tildeVect A).obj M) =
      (tildeVect A).map ((finiteProjectivePseudofunctor.mapId' f hf).hom.toNatTrans.app M) := by
  refine tildeVect_hom_ext fun m ↦ ?_
  refine (vapp_comp _ _ _).trans ?_
  rw [vapp_tildeVectPull]
  refine (vapp_mapId'_vpull _ h _ _).trans ?_
  exact ((vapp_tildeVect_map _ _).trans
    (congrArg _ (linearMap_mapId'_hom_pull f hf M m _ rfl))).symm

/-- law comp -/
theorem tildeVectPull_mapComp' (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (hfg : f ≫ g = fg)
    (h : (Spec.map f.as).op.toLoc ≫ (Spec.map g.as).op.toLoc = (Spec.map fg.as).op.toLoc)
    (M : finiteProjectivePseudofunctor.obj A) :
    (tildeVectPull fg M).hom ≫
        (vectPseudofunctor.mapComp' _ _ _ h).hom.toNatTrans.app ((tildeVect A).obj M) =
      (tildeVect C).map ((finiteProjectivePseudofunctor.mapComp' f g fg hfg).hom.toNatTrans.app M) ≫
        (tildeVectPull g _).hom ≫
          (vectPseudofunctor.map (Spec.map g.as).op.toLoc).toFunctor.map (tildeVectPull f M).hom := by
  refine tildeVect_hom_ext fun m ↦ ?_
  refine (vapp_comp _ _ _).trans ?_
  rw [vapp_tildeVectPull]
  refine (vapp_mapComp'_vpull _ _ _ h _ _).trans (Eq.symm ?_)
  refine (vapp_comp _ _ _).trans ?_
  refine (congrArg _ ((vapp_tildeVect_map _ _).trans
    (congrArg _ (linearMap_mapComp'_hom_pull f g fg hfg M m)))).trans ?_
  refine (vapp_comp _ _ _).trans ?_
  refine (congrArg _ (vapp_tildeVectPull g _ (pull f M m))).trans ?_
  rw [vapp_map_vpull, vapp_tildeVectPull]

variable {D : Type w} [Category.{v} D] (R : Dᵒᵖ ⥤ CommRingCat.{u})

private theorem naturality_comp_of_app {D₀ D₁ D₂ E₀ E₁ E₂ : Cat.{v, w}} {T₀₁ : D₀ ⟶ D₁}
    {T₁₂ : D₁ ⟶ D₂} {T₀₂ : D₀ ⟶ D₂} {U₀₁ : E₀ ⟶ E₁} {U₁₂ : E₁ ⟶ E₂} {U₀₂ : E₀ ⟶ E₂}
    {a₀ : D₀ ⟶ E₀} {a₁ : D₁ ⟶ E₁} {a₂ : D₂ ⟶ E₂} (n₀₁ : T₀₁ ≫ a₁ ≅ a₀ ≫ U₀₁)
    (n₁₂ : T₁₂ ≫ a₂ ≅ a₁ ≫ U₁₂) (n₀₂ : T₀₂ ≫ a₂ ≅ a₀ ≫ U₀₂) (mT : T₀₂ ≅ T₀₁ ≫ T₁₂)
    (mU : U₀₂ ≅ U₀₁ ≫ U₁₂)
    (h : ∀ X, n₀₂.hom.toNatTrans.app X ≫ mU.hom.toNatTrans.app (a₀.toFunctor.obj X) =
      a₂.toFunctor.map (mT.hom.toNatTrans.app X) ≫
        n₁₂.hom.toNatTrans.app (T₀₁.toFunctor.obj X) ≫
          U₁₂.toFunctor.map (n₀₁.hom.toNatTrans.app X)) :
    n₀₂.hom ≫ a₀ ◁ mU.hom = mT.hom ▷ a₂ ≫ (α_ _ _ _).hom ≫ T₀₁ ◁ n₁₂.hom ≫
      (α_ _ _ _).inv ≫ n₀₁.hom ▷ U₁₂ ≫ (α_ _ _ _).hom := by
  ext X
  simpa using h X

private theorem eq_comp_id_id {K : Type*} [Category K] {a b : K} (f : a ⟶ b) :
    f = f ≫ 𝟙 _ ≫ 𝟙 _ := by simp

/-- naturality 2-cell -/
noncomputable def vectToSpecNaturality {X Y : LocallyDiscrete Dᵒᵖ} (u : X ⟶ Y) :
    (vect R).map u ≫ (tildeVect (R.toPseudofunctor.obj Y)).toCatHom ≅
      (tildeVect (R.toPseudofunctor.obj X)).toCatHom ≫
        ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.comp vectPseudofunctor).map u :=
  Cat.Hom.isoMk <| NatIso.ofComponents (fun M ↦ tildeVectPull (R.toPseudofunctor.map u) M)
    fun g ↦ tildeVectPull_naturality (R.toPseudofunctor.map u) g

theorem law_comp' {X Y Z : LocallyDiscrete Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (hfg) (h)
    (M : finiteProjectivePseudofunctor.obj (R.toPseudofunctor.obj X)) : 
    (tildeVectPull (R.toPseudofunctor.map (f ≫ g)) M).hom ≫
      (vectPseudofunctor.mapComp' ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f)
        ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g)
        ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) h).hom.toNatTrans.app
          ((tildeVect _).obj M) = 
      (tildeVect _).map ((finiteProjectivePseudofunctor.mapComp' (R.toPseudofunctor.map f)
        (R.toPseudofunctor.map g) (R.toPseudofunctor.map (f ≫ g)) hfg).hom.toNatTrans.app M) ≫
        (tildeVectPull (R.toPseudofunctor.map g) _).hom ≫
          (vectPseudofunctor.map (Spec.map (R.toPseudofunctor.map g).as).op.toLoc).toFunctor.map
            (tildeVectPull (R.toPseudofunctor.map f) M).hom :=
  tildeVectPull_mapComp' (R.toPseudofunctor.map f) (R.toPseudofunctor.map g)
          (R.toPseudofunctor.map (f ≫ g)) _ _ M

theorem test {X Y Z : LocallyDiscrete Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (hfg) (h) : 
   (vectToSpecNaturality R (f ≫ g)).hom ≫
      (tildeVect (R.toPseudofunctor.obj X)).toCatHom ◁
          (vectPseudofunctor.mapComp' ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f)
              ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g)
              ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) h).hom =
    (finiteProjectivePseudofunctor.mapComp' (R.toPseudofunctor.map f) (R.toPseudofunctor.map g)
            (R.toPseudofunctor.map (f ≫ g)) hfg).hom ▷
        (tildeVect (R.toPseudofunctor.obj Z)).toCatHom ≫
      (α_ _ _ _).hom ≫ (vect R).map f ◁ (vectToSpecNaturality R g).hom ≫
          (α_ _ _ _).inv ≫ (vectToSpecNaturality R f).hom ▷
                ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.comp vectPseudofunctor).map g ≫
              (α_ _ _ _).hom :=
    naturality_comp_of_app (vectToSpecNaturality R f) (vectToSpecNaturality R g)
      (vectToSpecNaturality R (f ≫ g)) (finiteProjectivePseudofunctor.mapComp' (R.toPseudofunctor.map f) (R.toPseudofunctor.map g)
            (R.toPseudofunctor.map (f ≫ g)) hfg) (vectPseudofunctor.mapComp' ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f)
              ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g)
              ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) h) fun M ↦
        sorry

end TauCeti
