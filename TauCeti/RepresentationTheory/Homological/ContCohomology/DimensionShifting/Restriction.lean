/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.Basic
public import TauCeti.Algebra.Homology.DimensionShiftComparison

/-!
# Dimension shifting for restriction on continuous cochains

A topologically short exact sequence remains so on restriction. When the
middle representation is acyclic for both groups in positive degrees,
the comparison for the quotient shifts to the original representation.
-/

public noncomputable section

open CategoryTheory ContinuousCohomology TopRep HomologicalComplex

namespace CategoryTheory.ShortComplex.TopShortExact

variable {R : Type} [Ring R] [TopologicalSpace R]
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : ShortComplex (TopRep.{0} R G)} (hS : S.TopShortExact) (φ : H →ₜ* G)

include hS in
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem restrict : (S.map (TopRep.resFunctor (φ : H →* G))).TopShortExact where
  isEmbedding_f := hS.isEmbedding_f
  exact := hS.exact
  exists_continuous_section := hS.exists_continuous_section
  continuous_ρ₂ := hS.continuous_ρ₂.comp
    ((φ.continuous.comp continuous_fst).prodMk continuous_snd)

end CategoryTheory.ShortComplex.TopShortExact

namespace TopRep

variable {R : Type} [Ring R] [TopologicalSpace R]
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : H →ₜ* G) (X : TopRep.{0} R G)

local notation "U" => Functor.mapHomologicalComplex
  (forget₂ (TopModuleCat R) (ModuleCat R))
  (ComplexShape.up ℕ)

/-- The restriction of homogeneous cochains, viewed as a map of complexes of modules. -/
abbrev restrictHomogeneous :=
  (U).map ((homogeneousCochainsResNatTrans R φ).app X)

variable [LocallyCompactSpace G] [LocallyCompactSpace H]
  {S : ShortComplex (TopRep.{0} R G)} (hS : S.TopShortExact)

include hS in
theorem quasiIsoAt_restrictHomogeneous_succ (n : ℕ)
    (hs : ((U).obj S.X₂.homogeneousCochains).ExactAt (n + 1))
    (ht : ((U).obj (res (φ : H →* G) S.X₂).homogeneousCochains).ExactAt (n + 1))
    (hm : Epi (homologyMap (restrictHomogeneous φ S.X₂) n))
    (hr : QuasiIsoAt (restrictHomogeneous φ S.X₃) n) :
    QuasiIsoAt (restrictHomogeneous φ S.X₁) (n + 1) := by
  let t := homogeneousCochainsResNatTrans R φ
  let f : S.map (homogeneousCochainsFunctor R G) ⟶
      (S.map (resFunctor (φ : H →* G))).map (homogeneousCochainsFunctor R H) :=
    ShortComplex.homMk (t.app _) (t.app _) (t.app _)
      (t.naturality S.f).symm (t.naturality S.g).symm
  exact HomologySequence.quasiIsoAt_of_dimension_shift ((U).mapShortComplex.map f)
    hS.cochains_shortExact_moduleCat (hS.restrict φ).cochains_shortExact_moduleCat
    rfl hs ht hm hr

end TopRep
