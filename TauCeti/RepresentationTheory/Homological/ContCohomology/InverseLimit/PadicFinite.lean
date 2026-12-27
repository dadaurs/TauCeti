/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicKoszul

/-!
# Finiteness and vanishing for continuous cohomology of p-adic lattices

A finite discrete p-primary representation gives finite cohomology groups
in every degree. The upper bound by the rank also holds for arbitrary
discrete p-primary modules and their topological inverse limits.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits TopRep HomologicalComplex

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  (X : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p])))
  (hX : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × X.V ↦ X.ρ q.1 q.2)

local notation "K" => padicKoszul p d X

theorem finite_padicKoszul_homology [Finite X.V] (n : ℕ) : Finite ((K).homology n) := by
  have : Finite ((K).X n) := by
    change Finite (koszulCochainsInt R (Fin d) X.V (n : ℤ))
    infer_instance
  have : Finite ((K).cycles n) := Finite.of_injective _
    ((ModuleCat.mono_iff_injective _).mp (inferInstance : Mono ((K).iCycles n)))
  exact Finite.of_surjective _
    ((ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi ((K).homologyπ n)))

theorem isZero_padicKoszul_homology {n : ℕ} (hn : d < n) : IsZero ((K).homology n) := by
  have : Subsingleton (koszulCochainsInt R (Fin d) X.V (n : ℤ)) := by
    rw [koszulCochainsInt_natCast, koszulCochains_eq_bot (by simpa using hn)]
    infer_instance
  have : Subsingleton ((K).X n) := this
  exact ShortComplex.isZero_homology_of_isZero_X₂ ((K).sc n)
    (ModuleCat.isZero_of_subsingleton ((K).X n))

/-- The alternating comparison on discrete p-primary modules. -/
def discreteContinuousToKoszul [DiscreteTopology X.V] (hp : IsAddPGroup p X.V) (n : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology n X) ≅ (K).homology n := by
  have := quasiIso_continuousKoszulMap_discrete p d X hX hp
  exact (continuousInhomogeneousCochainsHomologyIso X hX n).symm ≪≫
    isoOfQuasiIsoAt (continuousKoszulMap p d X hX) n

include hX in
theorem finite_continuousCohomology [Finite X.V] [DiscreteTopology X.V]
    (hp : IsAddPGroup p X.V) (n : ℕ) : Finite (continuousCohomology n X) := by
  have := finite_padicKoszul_homology p d X n
  exact Finite.of_injective _ (discreteContinuousToKoszul p d X hX hp n).toLinearEquiv.injective

include hX in
theorem isZero_continuousCohomology [DiscreteTopology X.V] (hp : IsAddPGroup p X.V)
    {n : ℕ} (hn : d < n) : IsZero (continuousCohomology n X) := by
  have hz := (isZero_padicKoszul_homology p d X hn).of_iso
    (discreteContinuousToKoszul p d X hX hp n)
  rw [IsZero.iff_id_eq_zero]
  apply (forget₂ (TopModuleCat R) (ModuleCat R)).map_injective
  exact hz.eq_of_src _ _

variable {F : ℕᵒᵖ ⥤ TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}
  [∀ i, DiscreteTopology (F.obj i).V] {s : Cone F} (hs : IsLimit s)
  (hF : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (F.obj i).V ↦
    (F.obj i).ρ q.1 q.2) (hp : ∀ i, IsAddPGroup p (F.obj i).V)

include hs hF hp in
theorem isZero_continuousCohomology_of_isLimit {n : ℕ} (hn : d < n) :
    IsZero (continuousCohomology n s.pt) := by
  have hz := (isZero_padicKoszul_homology p d s.pt hn).of_iso (continuousToKoszul p d hs hF hp n)
  rw [IsZero.iff_id_eq_zero]
  apply (forget₂ (TopModuleCat R) (ModuleCat R)).map_injective
  exact hz.eq_of_src _ _

end TauCeti.IntegerLattice
