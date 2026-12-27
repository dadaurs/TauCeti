/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRegularTransport
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChangeLift

/-!
# Derived completed base change of coordinate quotients

For a ring map `A → B` with derived complete target, derived completed
base change carries `A/(x₁,…,xₘ)` to `B/(x₁,…,xₘ)` if the sequence and
its image are weakly regular. This is a quotient calculation for the
coordinate reduction of Bhatt–Scholze, Proposition 12.8, before applying
prismatic cohomology.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure RingTheory.Sequence

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : A →+* B) {I : Ideal B} (hI : I.FG) (hB : IsDerivedComplete I B)

local notation "T" => derivedCompletedBaseChange I hI f
local notation "S" => singleFunctor (ModuleCat B) 0
local notation "H" => homologyFunctor (ModuleCat B) 0
local notation "U" => derivedCompletedBaseChangeUnitIso I hI f hB

/-- The canonical unit comparison respects all scalar endomorphisms. -/
theorem completedUnit_act (a : A) :
    (transport T).map (act (.of A A) a) ≫ (U).hom =
      (U).hom ≫ (S).map (act (.of B B) (f a)) := by
  have he : act (.of A A) a ≫ Functor.LaxMonoidal.ε (ModuleCat.restrictScalars f) =
      Functor.LaxMonoidal.ε (ModuleCat.restrictScalars f) ≫
        (ModuleCat.restrictScalars f).map (act (.of B B) (f a)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Functor.LaxMonoidal.ε (ModuleCat.restrictScalars f) (a * x) =
      f a * (show B from Functor.LaxMonoidal.ε (ModuleCat.restrictScalars f) x)
    rw [ModuleCat.restrictScalars_η, ModuleCat.restrictScalars_η, map_mul]
  rw [← derivedCompletedLift_unit, derivedCompletedLift_post _ _ _ _
    (Y' := ModuleCat.of B B) hB, Functor.comp_map, derivedCompletedLift_pre, he]

/-- The initial discrete calculation, before quotienting. -/
def completedRegularUnit :
    RegularTransport f T (.of A A) (.of B B) where
  ge := t.isGE_of_iso (U).symm 0
  iso := (H).mapIso U ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app _
  comm a := by
    change (H).map ((transport T).map (act (.of A A) a)) ≫
      (H).map (U).hom ≫ (singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = _
    rw [← Category.assoc, ← Functor.map_comp, completedUnit_act, Functor.map_comp,
      Category.assoc]
    exact (congrArg ((H).map (U).hom ≫ ·)
      ((singleFunctorCompHomologyFunctorIso _ 0).hom.naturality
        (act (.of B B) (f a)))).trans (Category.assoc _ _ _).symm

variable (rs : List A) (hx : IsWeaklyRegular A rs) (hy : IsWeaklyRegular B (rs.map f))

/-- The discrete quotient calculation with scalar compatibility. -/
def completedRegularQuotient :
    RegularTransport f T (.of A (A ⧸ Ideal.ofList rs)) (.of B (B ⧸ Ideal.ofList (rs.map f))) := by
  have e := (completedRegularUnit f hI hB).quotientList rs hx hy
  exact e.congr
    (Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top])).toModuleIso
    (Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top])).toModuleIso

/-- Derived completed scalar extension of a quotient by a common weakly
regular sequence. No flatness hypothesis on the ring homomorphism is used. -/
def completedRegularQuotientIso :
    (transport T).obj (.of A (A ⧸ Ideal.ofList rs)) ≅
      (S).obj (.of B (B ⧸ Ideal.ofList (rs.map f))) :=
  (completedRegularQuotient f hI hB rs hx hy).derivedIso

end TauCeti.Prismatic.Nygaard
