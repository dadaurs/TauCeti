module

public import PJa

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent ModuleCat
open scoped ChangeOfRings Pseudofunctor.StrongTrans

universe u v w

namespace TauCeti
set_option profiler true
set_option profiler.threshold 500
variable {D : Type w} [Category.{v} D] (R : Dᵒᵖ ⥤ CommRingCat.{u})
open finiteProjectivePseudofunctor
theorem nat_app {X Y : LocallyDiscrete Dᵒᵖ} (u : X ⟶ Y) (M : (vect R).obj X) :
   (vectToSpecNaturality R u).hom.toNatTrans.app M = (tildeVectPull (R.toPseudofunctor.map u) M).hom := (rfl)
#check "a"
theorem t1 {X Y : LocallyDiscrete Dᵒᵖ} (u : X ⟶ Y) :
   ((R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map u) = (Spec.map (R.toPseudofunctor.map u).as).op.toLoc := (rfl)
#check "b"
theorem t2 {X Y Z : LocallyDiscrete Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f ≫
      (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g =
        (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map fg) : 
    (Spec.map (R.toPseudofunctor.map f).as).op.toLoc ≫ (Spec.map (R.toPseudofunctor.map g).as).op.toLoc = (Spec.map (R.toPseudofunctor.map fg).as).op.toLoc := h
#check "c"
theorem t3 {X Y Z : LocallyDiscrete Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f ≫
      (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g =
        (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map fg) (E) : 
   ((vectPseudofunctor.mapComp' _ _ _ h).hom.toNatTrans.app E) = (vectPseudofunctor.mapComp' _ _ _ (t2 R f g fg h)).hom.toNatTrans.app E := (rfl)
#check "d"
theorem t4 {X Y Z : LocallyDiscrete Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (hfg : R.toPseudofunctor.map f ≫ R.toPseudofunctor.map g = R.toPseudofunctor.map fg)
    (h : (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map f ≫
      (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map g =
        (R.rightOp ⋙ Scheme.Spec).op.toPseudofunctor.map fg)
    (M : (vect R).obj X) : True := by
  have := tildeVectPull_mapComp' (R.toPseudofunctor.map f) (R.toPseudofunctor.map g)
    (R.toPseudofunctor.map fg) hfg (t2 R f g fg h) M
  trivial
#check "e"
end TauCeti
