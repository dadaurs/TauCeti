module
public import Mathlib
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Sheafify
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.Topology.Sheaves.Cohomology.Instances
@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u
namespace AlgebraicGeometry.Scheme.Modules

/-- vanishing of higher direct images passes to abelian sheaves -/
theorem isZero_rightDerived_push {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) (n : ℕ)
    (h : IsZero ((f.higherDirectImage n).obj M)) :
    IsZero ((((Opens.map f.base).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).rightDerived n).obj
        ((toSheaf X).obj M)) :=
  ((toSheaf Y).map_isZero h).of_iso
    ((Opens.map f.base).sheafHigherDirectImageObjIsoSheafify _ _ _ n ≪≫
      (f.toSheafHigherDirectImageObjIsoSheafify M n).symm)
end AlgebraicGeometry.Scheme.Modules
#print axioms AlgebraicGeometry.Scheme.Modules.isZero_rightDerived_push
