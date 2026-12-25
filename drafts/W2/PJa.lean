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

/-- iso along a morphism equal to Spec f -/
noncomputable def tildeVectPullOfEq (f : A ⟶ B)
    (a : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec B.as)))
    (ha : a = (Spec.map f.as).op.toLoc) (M : finiteProjectivePseudofunctor.obj A) :
    (tildeVect B).obj ((finiteProjectivePseudofunctor.map f).toFunctor.obj M) ≅
      (vectPseudofunctor.map a).toFunctor.obj ((tildeVect A).obj M) :=
  tildeVectPull f M ≪≫ eqToIso (by rw [ha])

theorem tildeVectPullOfEq_naturality (f : A ⟶ B)
    (a : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec B.as)))
    (ha : a = (Spec.map f.as).op.toLoc) {M N : finiteProjectivePseudofunctor.obj A} (g : M ⟶ N) :
    (tildeVect B).map ((finiteProjectivePseudofunctor.map f).toFunctor.map g) ≫
        (tildeVectPullOfEq f a ha N).hom =
      (tildeVectPullOfEq f a ha M).hom ≫
        (vectPseudofunctor.map a).toFunctor.map ((tildeVect A).map g) := by
  subst ha
  simpa [tildeVectPullOfEq] using tildeVectPull_naturality f g

theorem tildeVectPullOfEq_mapId' (f : A ⟶ A) (hf : f = 𝟙 A)
    (a : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec A.as)))
    (ha : a = (Spec.map f.as).op.toLoc) (h : a = 𝟙 (LocallyDiscrete.mk (op (Spec A.as))))
    {t : (vectPseudofunctor.map a).toFunctor ⟶
      Cat.Hom.toFunctor (𝟙 (vectPseudofunctor.obj (.mk (op (Spec A.as)))))}
    (ht : t = (vectPseudofunctor.mapId' a h).hom.toNatTrans)
    {s : (finiteProjectivePseudofunctor.map f).toFunctor ⟶
      Cat.Hom.toFunctor (𝟙 (finiteProjectivePseudofunctor.obj A))}
    (hs : s = (finiteProjectivePseudofunctor.mapId' f hf).hom.toNatTrans)
    (M : finiteProjectivePseudofunctor.obj A) :
    (tildeVectPullOfEq f a ha M).hom ≫ t.app ((tildeVect A).obj M) =
      (tildeVect A).map (s.app M) := by
  subst ha ht hs
  have h1 : (tildeVectPullOfEq f _ rfl M) = tildeVectPull f M := by
    ext1; simp [tildeVectPullOfEq]
  rw [h1]
  exact tildeVectPull_mapId' f hf h M

theorem tildeVectPullOfEq_mapComp' (f : A ⟶ B) (g : B ⟶ C) (fg : A ⟶ C) (hfg : f ≫ g = fg)
    {a : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec B.as))}
    {b : LocallyDiscrete.mk (op (Spec B.as)) ⟶ .mk (op (Spec C.as))}
    {c : LocallyDiscrete.mk (op (Spec A.as)) ⟶ .mk (op (Spec C.as))}
    (ha : a = (Spec.map f.as).op.toLoc) (hb : b = (Spec.map g.as).op.toLoc)
    (hc : c = (Spec.map fg.as).op.toLoc) (h : a ≫ b = c)
    {t : (vectPseudofunctor.map c).toFunctor ⟶
      (vectPseudofunctor.map a ≫ vectPseudofunctor.map b).toFunctor}
    (ht : t = (vectPseudofunctor.mapComp' a b c h).hom.toNatTrans)
    {s : (finiteProjectivePseudofunctor.map fg).toFunctor ⟶
      (finiteProjectivePseudofunctor.map f ≫ finiteProjectivePseudofunctor.map g).toFunctor}
    (hs : s = (finiteProjectivePseudofunctor.mapComp' f g fg hfg).hom.toNatTrans)
    (M : finiteProjectivePseudofunctor.obj A) :
    (tildeVectPullOfEq fg c hc M).hom ≫ t.app ((tildeVect A).obj M) =
      (tildeVect C).map (s.app M) ≫
        (tildeVectPullOfEq g b hb _).hom ≫
          (vectPseudofunctor.map b).toFunctor.map (tildeVectPullOfEq f a ha M).hom := by
  subst ha hb hc ht hs
  have h1 {A B : LocallyDiscrete CommRingCat.{u}} (f : A ⟶ B)
      (M : finiteProjectivePseudofunctor.obj A) :
      (tildeVectPullOfEq f _ rfl M) = tildeVectPull f M := by
    ext1; simp [tildeVectPullOfEq]
  rw [h1, h1, h1]
  exact tildeVectPull_mapComp' f g fg hfg h M

theorem naturality_comp_of_app {D₀ D₁ D₂ E₀ E₁ E₂ : Cat.{v, w}} {T₀₁ : D₀ ⟶ D₁}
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

theorem eq_comp_id_id {K : Type*} [Category K] {a b : K} (f : a ⟶ b) :
    f = f ≫ 𝟙 _ ≫ 𝟙 _ := by simp

variable {D : Type w} [Category.{v} D] (R : Dᵒᵖ ⥤ CommRingCat.{u})

/-- naturality 2-cell -/
noncomputable def vectToSpecNaturality {X Y : LocallyDiscrete Dᵒᵖ} (u : X ⟶ Y) :
    (vect R).map u ≫ (tildeVect (R.toPseudofunctor.obj Y)).toCatHom ≅
      (tildeVect (R.toPseudofunctor.obj X)).toCatHom ≫
        ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.comp vectPseudofunctor).map u :=
  Cat.Hom.isoMk <| NatIso.ofComponents
    (fun M ↦ tildeVectPullOfEq (R.toPseudofunctor.map u)
      ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map u) rfl M)
    fun g ↦ tildeVectPullOfEq_naturality (R.toPseudofunctor.map u) _ rfl g


end TauCeti
