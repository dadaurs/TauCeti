/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ToOrdinary
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Comparison
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Restriction from continuous to ordinary cohomology

For a locally compact source, dehomogenize continuous cochains and restrict
along an abstract group homomorphism. This gives a linear comparison map on
Mathlib's cohomology objects, with an explicit formula on cocycle classes.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex

universe u

variable {k G D : Type u} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [Group D]
  (X : TopRep.{u} k G) (A : Rep k D) (φ : D →* G) (e : X.V →ₗ[k] A)
  (he : ∀ g m, e (X.ρ (φ g) m) = A.ρ g (e m))
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (n : ℕ)

local notation "r" => toOrdinaryCochains X A φ e he hX
local notation "i" => continuousInhomogeneousCochainsHomologyIso X hX n

/-- Restriction from continuous cohomology to abstract group cohomology. -/
def toOrdinaryCohomology :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n X) ⟶
      groupCohomology A n :=
  (i).inv ≫ homologyMap r n

@[reassoc (attr := simp)]
theorem toOrdinaryCohomology_comp :
    (i).hom ≫ toOrdinaryCohomology X A φ e he hX n = homologyMap r n := by
  simp [toOrdinaryCohomology]

@[reassoc]
theorem toOrdinaryCohomology_π :
    (continuousInhomogeneousCochains X hX).homologyπ n ≫ (i).hom ≫
      toOrdinaryCohomology X A φ e he hX n =
      cyclesMap r n ≫ groupCohomology.π A n := by
  rw [toOrdinaryCohomology_comp, homologyπ_naturality]

theorem isIso_toOrdinaryCohomology_iff :
    IsIso (toOrdinaryCohomology X A φ e he hX n) ↔ QuasiIsoAt r n := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ← toOrdinaryCohomology_comp]
  constructor
  · intro
    infer_instance
  · intro h
    exact IsIso.of_isIso_comp_left (i).hom _

end TopRep
