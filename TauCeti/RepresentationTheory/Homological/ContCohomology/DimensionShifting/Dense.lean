/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero

/-!
# Restriction in degree zero along a dense homomorphism

The comparison on the underlying modules of continuous cohomology is the
homology map of restriction on the forgotten homogeneous complexes. In
degree zero, fixed points under a dense image are fixed by the entire group.
-/

public section

open CategoryTheory ContinuousCohomology HomologicalComplex

namespace TopRep

variable {R : Type} [Ring R] [TopologicalSpace R]
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : H →ₜ* G) (X : TopRep.{0} R G)

local notation "U" => forget₂ (TopModuleCat R) (ModuleCat R)
local notation "Y" => res (φ : H →* G) X

theorem quasiIsoAt_restrictHomogeneous_iff (n : ℕ) :
    QuasiIsoAt (restrictHomogeneous φ X) n ↔
      IsIso ((U).map (ContinuousCohomology.resMap φ (𝟙 (Y)) n)) := by
  have h : ContinuousCohomology.cochainsResMap φ (𝟙 (Y)) =
      (homogeneousCochainsResNatTrans R φ).app X := by
    simp [ContinuousCohomology.cochainsResMap]
  rw [quasiIsoAt_iff_isIso_homologyMap, ContinuousCohomology.resMap_eq, h,
    ← isIso_comp_right_iff _ ((((Y).homogeneousCochains).sc n).mapHomologyIso (U)).hom,
    ← isIso_comp_left_iff (((X.homogeneousCochains.sc n).mapHomologyIso (U)).hom)
      ((U).map _)]
  exact iff_of_eq (congrArg IsIso (ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor _ _ n).map ((homogeneousCochainsResNatTrans R φ).app X)) (U)))

theorem quasiIsoAt_restrictHomogeneous_zero [T2Space X.V] (hφ : DenseRange φ)
    (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) :
    QuasiIsoAt (restrictHomogeneous φ X) 0 := by
  rw [quasiIsoAt_restrictHomogeneous_iff,
    ← isIso_comp_right_iff _ ((U).map (zeroIso (Y)).hom), ← Functor.map_comp,
    TauCeti.ContinuousCohomology.map_comp_zeroIso_hom, Functor.map_comp,
    isIso_comp_left_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    exact Subtype.ext e
  · intro y
    refine ⟨⟨y.val, fun g ↦ ?_⟩, rfl⟩
    exact congrFun (hφ.equalizer (hX.comp (continuous_id.prodMk (continuous_const
      (y := y.val)))) (continuous_const (y := y.val)) (funext fun a ↦ y.property a)) g

theorem exactAt_forget_homogeneous_iff (n : ℕ) :
    (((U).mapHomologicalComplex _).obj X.homogeneousCochains).ExactAt n ↔
      Subsingleton (continuousCohomology n X) := by
  rw [exactAt_iff_isZero_homology]
  exact ((X.homogeneousCochains.sc n).mapHomologyIso (U)).isZero_iff.trans
    ModuleCat.isZero_iff_subsingleton

end TopRep
