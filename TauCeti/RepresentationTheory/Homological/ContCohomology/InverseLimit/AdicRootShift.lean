/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicRootShift
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicRootDerived
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedComposition

/-!
# Changing q to q^p by a second décalage

The substitution on the full root tower identifies the two continuous
complexes. If q^p − 1 = (q − 1)b and both factors are regular, the integral
logarithmic complex at q^p therefore computes the derived décalage by b
of the logarithmic complex at q.
-/

public noncomputable section

open CategoryTheory HomologicalComplex ComplexShape

universe w z

namespace TopRep

variable {R : Type} [CommRing R] [TopologicalSpace R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : TopRep.{0} R G} (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)

private theorem continuousCochainsIntMap_retract (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) :
    continuousCochainsIntMap (.id G) f hX hY ≫ continuousCochainsIntMap (.id G) g hY hX =
      𝟙 _ := by
  have e : continuousInhomogeneousCochainsMap X Y (.id G) f hX hY ≫
      continuousInhomogeneousCochainsMap Y X (.id G) g hY hX = 𝟙 _ := by
    ext n c t
    simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, id_f,
      ModuleCat.hom_id, LinearMap.id_apply]
    erw [continuousInhomogeneousCochainsMap_f_apply (.id G) g hY hX,
      continuousInhomogeneousCochainsMap_f_apply (.id G) f hX hY]
    change (f ≫ g).hom (c t) = c t
    rw [h]
    rfl
  unfold continuousCochainsIntMap
  rw [← extendMap_comp, e, extendMap_id]

/-- Coefficient isomorphisms act on integer-indexed continuous cochains. -/
def continuousCochainsIntCongr (e : X ≅ Y) :
    continuousCochainsInt X hX ≅ continuousCochainsInt Y hY where
  hom := continuousCochainsIntMap (.id G) e.hom hX hY
  inv := continuousCochainsIntMap (.id G) e.inv hY hX
  hom_inv_id := continuousCochainsIntMap_retract hX hY _ _ e.hom_inv_id
  inv_hom_id := continuousCochainsIntMap_retract hY hX _ _ e.inv_hom_id

end TopRep

namespace DerivedCategory

/-- Transport derived décalage along equality of regular parameters. -/
def principalDecalageCongr {R : Type*} [CommRing R] [HasDerivedCategory.{z} (ModuleCat R)]
    {a b : R} (ha : IsRegular a) (hb : IsRegular b) (h : a = b) :
    principalDecalage ha ≅ principalDecalage hb := by
  subst b
  exact Iso.refl _

end DerivedCategory

namespace TauCeti.IntegerLattice

open PadicInt QTorus TopRep DerivedCategory

variable {p : ℕ} [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R]
  {I : Ideal R} [IsAdicComplete I R] [t : TopologicalSpace R]
  (u : AdicRoots p I) (ht : t = I.adicTopology) (hI : I.FG) [T2Space R]
  [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

local notation "X" => adicRootTorus u ht hI (Fin d)
local notation "Y" => adicRootTorus u.shift ht hI (Fin d)
local notation "hX" => continuous_adicRootTorus u ht hI (Fin d)
local notation "hY" => continuous_adicRootTorus u.shift ht hI (Fin d)

/-- The substitution isomorphism transported to the derived limits of reductions. -/
def rootDerivedShift :
    rootDerivedCochains d u.shift ht hI ≅ rootDerivedCochains d u ht hI := by
  have : IsAdicComplete I (X).V := Ideal.isAdicComplete_extendedIdealCompletion I hI
  have : IsAdicComplete I (Y).V := Ideal.isAdicComplete_extendedIdealCompletion I hI
  exact (derivedAdicCochainsIso I (Y) rfl (hY)).symm ≪≫
    Q.mapIso (continuousCochainsIntCongr (hY) (hX) (rootShiftIso u ht hI (Fin d))) ≪≫
    derivedAdicCochainsIso I (X) rfl (hX)

variable {b : R} (hr : IsRegular ((u.q 0 : R) - 1)) (hb : IsRegular b)
  (he : ((u.q 0 : R) - 1) * b = (↑(u.q 0 ^ p) : R) - 1)

/-- Derived comparison for the divided Frobenius parameter. -/
def logComplexShift :
    (principalDecalage hb).obj (Q.obj (completedLogComplex I (u.q 0) (Fin d))) ≅
      Q.obj (completedLogComplex I (u.q 0 ^ p) (Fin d)) := by
  have e : ((u.q 0 : R) - 1) * b = (u.shift.q 0 : R) - 1 := by
    rw [u.shift_zero, he]
  have hs : IsRegular ((u.shift.q 0 : R) - 1) := e ▸ hr.mul hb
  rw [← u.shift_zero]
  exact (principalDecalage hb).mapIso (rootDerivedComparison d u ht hI hr).symm ≪≫
    (principalDecalageMulIso hr hb).app _ ≪≫
    (principalDecalageCongr (hr.mul hb) hs e).app _ ≪≫
    (principalDecalage hs).mapIso (rootDerivedShift d u ht hI).symm ≪≫
    rootDerivedComparison d u.shift ht hI hs

end TauCeti.IntegerLattice
