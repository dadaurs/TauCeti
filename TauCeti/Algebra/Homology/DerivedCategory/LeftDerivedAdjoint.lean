/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.HomotopyCategory.Functor
public import TauCeti.CategoryTheory.Functor.Derived.OfAdjunction

/-!
# The left adjoint of the derived functor of an exact functor

Let `L ⊣ R` be an adjunction between abelian categories, where `R` is exact. If the functor induced
by `R` on unbounded derived categories has a left adjoint `L'`, then `L'` is the left derived
functor of `L` (`CategoryTheory.Adjunction.isLeftDerivedFunctor_of_mapDerivedCategory`). No
resolutions of the complexes in the source of `L` are needed, so this applies to reflections onto
exact subcategories of categories without enough projective objects.
-/

public section

open CategoryTheory Functor Limits DerivedCategory HomologicalComplex

universe w w' v v' u u'

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive] (a : L ⊣ R)
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {L' : DerivedCategory C ⥤ DerivedCategory D} (b : L' ⊣ R.mapDerivedCategory)

/-- For an adjunction `L ⊣ R` with `R` exact, and a left adjoint `L'` of the functor induced by `R`
on derived categories, the comparison `L'(K) ⟶ L(K)` for complexes `K`. -/
noncomputable def mapDerivedCategoryLeftDerivedCounit :
    Qh ⋙ L' ⟶ L.mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  (a.mapHomotopyCategory (.up ℤ)).leftDerivedCounit b R.mapDerivedCategoryFactorsh.symm

/-- The comparison `L'(K) ⟶ L(K)` is the transpose of the unit `K ⟶ R(L(K))`. -/
@[reassoc]
lemma unit_app_comp_map_mapDerivedCategoryLeftDerivedCounit_app
    (K : HomotopyCategory C (.up ℤ)) :
    b.unit.app (Qh.obj K) ≫
        R.mapDerivedCategory.map ((a.mapDerivedCategoryLeftDerivedCounit b).app K) =
      Qh.map ((a.mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        R.mapDerivedCategoryFactorsh.inv.app ((L.mapHomotopyCategory (.up ℤ)).obj K) :=
  unit_app_comp_map_leftDerivedCounit_app _ _ _ K

/-- **The left adjoint of the derived functor of an exact functor is a left derived functor.** Let
`L ⊣ R` be an adjunction between abelian categories, where `R` is exact. If the functor induced by
`R` on unbounded derived categories has a left adjoint `L'`, then `L'` is the total left derived
functor of `L`. -/
theorem isLeftDerivedFunctor_of_mapDerivedCategory :
    L'.IsLeftDerivedFunctor (a.mapDerivedCategoryLeftDerivedCounit b)
      (HomotopyCategory.quasiIso C (.up ℤ)) :=
  (a.mapHomotopyCategory (.up ℤ)).isLeftDerivedFunctor b _
    (HomotopyCategory.quasiIso D (.up ℤ)) _

end CategoryTheory.Adjunction
