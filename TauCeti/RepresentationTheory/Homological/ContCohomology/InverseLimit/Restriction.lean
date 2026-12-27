/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor
public import TauCeti.RepresentationTheory.Continuous.TopRep.ResLimits
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.QuasiIso

/-!
# Restriction on inverse limits of continuous cochains

Restriction on a limit representation is the map of inverse limits induced
by the level maps. When the two cochain towers have degreewise surjective
shifts, a comparison at each level suffices.
-/

public noncomputable section

namespace TauCeti.ContinuousCohomology

open CategoryTheory Limits Opposite TopRep
open _root_.ContinuousCohomology

variable {R : Type} [Ring R] [TopologicalSpace R]
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : H →ₜ* G) {X : ℕᵒᵖ ⥤ TopRep.{0} R G} {s : Cone X} (hs : IsLimit s)

local notation "U" => Functor.mapHomologicalComplex
  (forget₂ (TopModuleCat R) (ModuleCat R)) (ComplexShape.up ℕ)
local notation "F" => resFunctor (φ : H →* G)

/-- Homogeneous cochains carry an arbitrary limit cone to the algebraic tower limit. -/
def cochainConeIso : (U).obj s.pt.homogeneousCochains ≅ (cochainTower X).limComplex :=
  IsLimit.conePointUniqueUpToIso
    (isLimitOfPreserves (homogeneousCochainsFunctor R G ⋙ (U)) hs)
    (cochainTower X).isLimitLimComplexCone

@[reassoc]
theorem cochainConeIso_hom_π (n : ℕ) :
    (cochainConeIso hs).hom ≫ (cochainTower X).limComplexπ n =
      (U).map ((homogeneousCochainsFunctor R G).map (s.π.app (op n))) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (op n)

/-- The map of cochain towers induced by restriction. -/
def restrictCochainTower (X : ℕᵒᵖ ⥤ TopRep.{0} R G) :
    cochainTower X ⟶ cochainTower (X ⋙ (F)) where
  app i := restrictHomogeneous φ (X.obj i)
  naturality i j u := by
    exact (Functor.map_comp (U) _ _).symm.trans
      ((congrArg (U).map ((homogeneousCochainsResNatTrans R φ).naturality (X.map u))).trans
        (Functor.map_comp (U) _ _))

theorem restrictHomogeneous_cochainConeIso :
    restrictHomogeneous φ s.pt ≫ (cochainConeIso (isLimitOfPreserves (F) hs)).hom =
      (cochainConeIso hs).hom ≫ ComplexTower.limComplexMap (restrictCochainTower φ X) := by
  apply (cochainTower (X ⋙ (F))).isLimitLimComplexCone.hom_ext
  intro i
  obtain ⟨n⟩ := i
  rw [ComplexTower.limComplexCone_π_app, Category.assoc, Category.assoc,
    ComplexTower.limComplexMap_comp_π, cochainConeIso_hom_π, cochainConeIso_hom_π_assoc]
  exact (Functor.map_comp (U) _ _).symm.trans
    ((congrArg (U).map ((homogeneousCochainsResNatTrans R φ).naturality
      (s.π.app (op n))).symm).trans (Functor.map_comp (U) _ _))

include hs in
theorem quasiIso_restrictHomogeneous_of_isLimit
    (hG : ∀ n, Function.Surjective ((cochainTower X).term n).shift)
    (hH : ∀ n, Function.Surjective ((cochainTower (X ⋙ (F))).term n).shift)
    (h : ∀ i, QuasiIso (restrictHomogeneous φ (X.obj i))) :
    QuasiIso (restrictHomogeneous φ s.pt) := by
  have := ComplexTower.quasiIso_limComplexMap (restrictCochainTower φ X) h hG hH
  rw [← quasiIso_iff_comp_right (restrictHomogeneous φ s.pt)
    (cochainConeIso (isLimitOfPreserves (F) hs)).hom, restrictHomogeneous_cochainConeIso]
  infer_instance

include hs in
theorem quasiIso_restrictHomogeneous_of_surjective
    [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun q : G × (X.obj i).V ↦ (X.obj i).ρ q.1 q.2)
    (hπ : ∀ i : ℕ, Function.Surjective (X.map (homOfLE (Nat.le_succ i)).op).hom)
    (h : ∀ i, QuasiIso (restrictHomogeneous φ (X.obj i))) :
    QuasiIso (restrictHomogeneous φ s.pt) := by
  have : ∀ i, DiscreteTopology ((X ⋙ (F)).obj i).V :=
    fun i ↦ inferInstanceAs (DiscreteTopology (X.obj i).V)
  refine quasiIso_restrictHomogeneous_of_isLimit φ hs (cochainTower_shift_surjective X hX hπ)
    (cochainTower_shift_surjective (X ⋙ (F)) ?_ hπ) h
  intro i
  exact (hX i).comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)

end TauCeti.ContinuousCohomology
