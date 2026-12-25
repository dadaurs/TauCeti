module

public import PB

public section

open CategoryTheory ModuleCat Bicategory Opposite
open scoped ChangeOfRings TensorProduct Pseudofunctor.StrongTrans

universe u v w t
set_option profiler true
set_option profiler.threshold 700

namespace TauCeti.vect

variable {C : Type w} [Category.{v} C] {R R' : C ⥤ CommRingCat.{u}} (ρ : R ⟶ R')
  {X Y Z: Cᵒᵖ}  {M N : (vect R).obj (.mk (op X))}
  (u : Y ⟶ X) (g : Z ⟶ Y) (gu : Z ⟶ X) (h : g ≫ u = gu)

set_option pp.explicit true
set_option pp.funBinderTypes true
set_option pp.proofs true
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
set_option pp.universes true
theorem c1 (hh : u.op ≫ g.op = gu.op) (y) :  ((lin ((vect R).compIso u.op g.op gu.op hh M).inv).comp (pl g _)) y = lin ((vect R).compIso u.op g.op gu.op hh M).inv (pl g _ y) := by
  have := LinearMap.comp_apply (lin ((vect R).compIso u.op g.op gu.op hh M).inv) (pl g _) y
  trace_state
  exact this
end TauCeti.vect
