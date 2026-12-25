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
    (hcomp : ∀ {X Y Z : LocallyDiscrete K} (f : X ⟶ Y) (g : Y ⟶ Z) (M : F.obj X),
      (n (f ≫ g)).hom.app M ≫ (G.mapComp' (P.map f) (P.map g) (P.map (f ≫ g))
        (LocallyDiscrete.eq_of_hom (P.mapComp f g).hom).symm).hom.toNatTrans.app ((a X).obj M) =
        (a Z).map ((F.mapComp f g).hom.toNatTrans.app M) ≫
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
    exact naturality_comp_of_app _ _ _ _ _ fun M ↦ hcomp f g M

variable {D : Type w} [Category.{v} D] (R : Dᵒᵖ ⥤ CommRingCat.{u})


variable {X Y Z : LocallyDiscrete Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (M : (vect R).obj X)
set_option profiler true
set_option profiler.threshold 300
theorem x0 (h) (h') : 
    (vectPseudofunctor.mapComp' ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) h) = 
      (vectPseudofunctor.mapComp' (b₀ := .mk (op (Spec (R.toPseudofunctor.obj X).as)))
       (b₁ := .mk (op (Spec (R.toPseudofunctor.obj Y).as)))
       (b₂ := .mk (op (Spec (R.toPseudofunctor.obj Z).as))) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) h') := (rfl)
#check "0"
theorem x1 (h) (h') : 
    (vectPseudofunctor.mapComp' ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) h).hom.toNatTrans = 
      (vectPseudofunctor.mapComp' (b₀ := .mk (op (Spec (R.toPseudofunctor.obj X).as)))
       (b₁ := .mk (op (Spec (R.toPseudofunctor.obj Y).as)))
       (b₂ := .mk (op (Spec (R.toPseudofunctor.obj Z).as))) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) h').hom.toNatTrans := (rfl)
#check "1"
theorem x2 (h) (h') : 
    (vectPseudofunctor.mapComp' ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) h).hom.toNatTrans.app ((tildeVect (R.toPseudofunctor.obj X)).obj M) = 
      (vectPseudofunctor.mapComp' (b₀ := .mk (op (Spec (R.toPseudofunctor.obj X).as)))
       (b₁ := .mk (op (Spec (R.toPseudofunctor.obj Y).as)))
       (b₂ := .mk (op (Spec (R.toPseudofunctor.obj Z).as))) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) h').hom.toNatTrans.app ((tildeVect (R.toPseudofunctor.obj X)).obj M) := (rfl)
#check "2"
theorem x4 (h) (h') : (tildeVect (R.toPseudofunctor.obj Z)).map
        ((finiteProjectivePseudofunctor.mapComp' (R.toPseudofunctor.map f) (R.toPseudofunctor.map g)
                      (R.toPseudofunctor.map (f ≫ g)) h).hom.toNatTrans.app
          M) =(tildeVect (R.toPseudofunctor.obj Z)).map
        ((finiteProjectivePseudofunctor.mapComp' (R.toPseudofunctor.map f) (R.toPseudofunctor.map g)
                      (R.toPseudofunctor.map (f ≫ g)) h').hom.toNatTrans.app
          M) := (rfl)
#check "4"
theorem x5 (h) (h') :
     (vectPseudofunctor.map ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g)).toFunctor.map
        (tildeVectPullOfEq (R.toPseudofunctor.map f) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f) h M).hom =
     (vectPseudofunctor.map (X := .mk (op (Spec (R.toPseudofunctor.obj Y).as)))
       (Y := .mk (op (Spec (R.toPseudofunctor.obj Z).as))) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g)).toFunctor.map
        (tildeVectPullOfEq (R.toPseudofunctor.map f) ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f) h' M).hom := (rfl)
#check "5"
theorem x6 (h) : True := by
  have := tildeVectPullOfEq_mapComp' (R.toPseudofunctor.map f) (R.toPseudofunctor.map g)
        (R.toPseudofunctor.map (f ≫ g)) h (a := (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f) (b := (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g) (c := (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map (f ≫ g)) rfl rfl rfl 
         (LocallyDiscrete.eq_of_hom ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.mapComp f g).hom).symm M
  trivial
#check "6"
end TauCeti
