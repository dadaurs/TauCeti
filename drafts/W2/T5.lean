module

public import PJa

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent ModuleCat
open scoped ChangeOfRings Pseudofunctor.StrongTrans

universe u v w v' u' v₁ u₁ v₂ u₂

namespace TauCeti

/-- strong trans from comps -/
@[expose, simps app naturality]
def strongTransOfApp {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
    (F : LocallyDiscrete K ⥤ᵖ Cat.{v, u}) (P : LocallyDiscrete K ⥤ᵖ LocallyDiscrete L)
    (G : LocallyDiscrete L ⥤ᵖ Cat.{v, u}) (a : ∀ X, F.obj X ⥤ G.obj (P.obj X))
    (n : ∀ {X Y : LocallyDiscrete K} (u : X ⟶ Y),
      (F.map u).toFunctor ⋙ a Y ≅ a X ⋙ (G.map (P.map u)).toFunctor)
    (hid : ∀ (X : LocallyDiscrete K) (M : F.obj X),
      (n (𝟙 X)).hom.app M ≫ (G.mapId' (P.map (𝟙 X))
        (LocallyDiscrete.eq_of_hom (P.mapId X).hom)).hom.toNatTrans.app ((a X).obj M) =
        (a X).map ((F.mapId X).hom.toNatTrans.app M))
    (hcomp : ∀ {X Y Z : LocallyDiscrete K} (f : X ⟶ Y) (g : Y ⟶ Z)
      {s : (F.map (f ≫ g)).toFunctor ⟶ (F.map f ≫ F.map g).toFunctor}
      (_ : s = (F.mapComp f g).hom.toNatTrans)
      {t : (G.map (P.map (f ≫ g))).toFunctor ⟶ (G.map (P.map f) ≫ G.map (P.map g)).toFunctor}
      (_ : t = (G.mapComp' (P.map f) (P.map g) (P.map (f ≫ g))
        (LocallyDiscrete.eq_of_hom (P.mapComp f g).hom).symm).hom.toNatTrans) (M : F.obj X),
      (n (f ≫ g)).hom.app M ≫ t.app ((a X).obj M) =
        (a Z).map (s.app M) ≫
          (n g).hom.app ((F.map f).toFunctor.obj M) ≫
            (G.map (P.map g)).toFunctor.map ((n f).hom.app M)) :
    F ⟶ P.comp G where
  app X := (a X).toCatHom
  naturality u := Cat.Hom.isoMk (n u)
  naturality_naturality η := Pseudofunctor.naturality_naturality_of_locallyDiscrete F
    (P.comp G) (fun X ↦ (a X).toCatHom) (fun u ↦ Cat.Hom.isoMk (n u)) η
  naturality_id X := by
    rw [Pseudofunctor.comp_mapId_eq_mapId']
    ext M
    exact (hid X M).trans (eq_comp_id_id _)
  naturality_comp f g := by
    rw [Pseudofunctor.comp_mapComp_eq_mapComp']
    exact naturality_comp_of_app _ _ _ _ _ fun M ↦ hcomp f g rfl rfl M

variable {D : Type w} [Category.{v} D] (R : Dᵒᵖ ⥤ CommRingCat.{u})

/-- strong trans -/
noncomputable def vectToSpec : vect R ⟶
    (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.comp vectPseudofunctor :=
  strongTransOfApp (vect R) (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor vectPseudofunctor
    (fun X ↦ tildeVect (R.toPseudofunctor.obj X))
    (fun u ↦ NatIso.ofComponents
      (fun M ↦ tildeVectPullOfEq (R.toPseudofunctor.map u)
        ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map u) rfl M)
      fun g ↦ tildeVectPullOfEq_naturality (R.toPseudofunctor.map u) _ rfl g)
    (fun X M ↦ by
      rw [Pseudofunctor.comp_mapId_eq_mapId']
      exact tildeVectPullOfEq_mapId' (R.toPseudofunctor.map (𝟙 X))
        (LocallyDiscrete.eq_of_hom (R.toPseudofunctor.mapId X).hom) _ rfl _ M)
    fun f g s hs t ht M ↦ by
      rw [Pseudofunctor.comp_mapComp_eq_mapComp'] at hs
      exact tildeVectPullOfEq_mapComp' (R.toPseudofunctor.map f) (R.toPseudofunctor.map g)
        (R.toPseudofunctor.map (f ≫ g)) _ rfl rfl rfl _ ht hs M

end TauCeti
