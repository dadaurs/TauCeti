/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicAlternating

/-!
# The p-adic lattice comparison with Koszul cochains

For discrete p-primary coefficients and for inverse limits of such
representations, continuous cohomology is computed by the Koszul complex
of the coordinate differences (BMS1, Lemma 7.3). The inverse limit is
taken in topological representations, with no surjectivity assumption
on the transition maps.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits TopRep HomologicalComplex

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]

local notation "Γ" => Multiplicative (Fin d → ℤ_[p])

theorem quasiIso_continuousKoszulMap_discrete
    (M : TopRep.{0} R Γ) [DiscreteTopology M.V]
    (hM : Continuous fun q : Γ × M.V ↦ M.ρ q.1 q.2) (hp : IsAddPGroup p M.V) :
    QuasiIso (continuousKoszulMap p d M hM) :=
  (quasiIso_continuousKoszulMap_iff p d M hM).mpr
    ((quasiIso_restrictDiscreteSource_iff _ _ _).mpr (quasiIso_toPadic_discrete p d M hM hp))

theorem quasiIso_continuousKoszulMap_adic (I : Ideal R) (hp : (p : R) ∈ I.radical)
    (M : TopRep.{0} R Γ) [IsAdicComplete I M.V] (ht : M.hV3 = I.adicModuleTopology M.V)
    (hM : Continuous fun q : Γ × M.V ↦ M.ρ q.1 q.2) :
    QuasiIso (continuousKoszulMap p d M hM) :=
  (quasiIso_continuousKoszulMap_iff p d M hM).mpr
    (quasiIso_restrictDiscreteSource_adic p d I hp M ht hM)

variable {X : ℕᵒᵖ ⥤ TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))} {s : Cone X} (hs : IsLimit s)
  [∀ i, DiscreteTopology (X.obj i).V]
  (hX : ∀ i, Continuous fun q : (Multiplicative (Fin d → ℤ_[p])) × (X.obj i).V ↦
    (X.obj i).ρ q.1 q.2)
  (hp : ∀ i, IsAddPGroup p (X.obj i).V)

local notation "hM" => continuous_ρ_of_isLimit hs hX

include hp in
theorem quasiIso_continuousKoszulMap_of_isLimit :
    QuasiIso (continuousKoszulMap p d s.pt (hM)) :=
  (quasiIso_continuousKoszulMap_iff p d s.pt (hM)).mpr
    (quasiIso_restrictDiscreteSource_of_isLimit p d hs hX hp)

theorem quasiIso_continuousKoszulMap_of_killed
    (hk : ∀ i : ℕ, ∀ x : (X.obj (.op i)).V, p ^ i • x = 0) :
    QuasiIso (continuousKoszulMap p d s.pt (hM)) :=
  quasiIso_continuousKoszulMap_of_isLimit p d hs hX (fun i x ↦ ⟨i.unop, hk i.unop x⟩)

/-- The comparison on Mathlib continuous cohomology after forgetting the topology. -/
def continuousToKoszul (n : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology n s.pt) ≅
      (padicKoszul p d s.pt).homology n := by
  have := quasiIso_continuousKoszulMap_of_isLimit p d hs hX hp
  exact (continuousInhomogeneousCochainsHomologyIso s.pt (hM) n).symm ≪≫
    isoOfQuasiIsoAt (continuousKoszulMap p d s.pt (hM)) n

theorem continuousToKoszul_hom (n : ℕ) :
    (continuousInhomogeneousCochainsHomologyIso s.pt (hM) n).hom ≫
        (continuousToKoszul p d hs hX hp n).hom =
      homologyMap (continuousKoszulMap p d s.pt (hM)) n := by
  simp [continuousToKoszul]

end TauCeti.IntegerLattice
