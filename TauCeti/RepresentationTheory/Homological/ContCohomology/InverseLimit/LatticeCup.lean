/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.AdicLattice
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DiscreteRestriction

/-!
# Cup products under the lattice comparison

The comparison for complete adic modules carries any continuous
equivariant pairing to the pairing on the ordinary cohomology of the
restricted representations. The ideals of definition may differ.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits TopRep

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]

local notation "Γ" => Multiplicative (Fin d → ℤ_[p])

theorem continuousToOrdinary_hom_eq
    {F : ℕᵒᵖ ⥤ TopRep.{0} R Γ} {s : Cone F} (hs : IsLimit s)
    [∀ i, DiscreteTopology (F.obj i).V]
    (hF : ∀ i, Continuous fun q : Γ × (F.obj i).V ↦ (F.obj i).ρ q.1 q.2)
    (hp : ∀ i, IsAddPGroup p (F.obj i).V) (n : ℕ) :
    (continuousToOrdinary p d hs hF hp n).hom = restrictClasses (toPadic p d) s.pt n := by
  rw [← cancel_epi (continuousInhomogeneousCochainsHomologyIso s.pt
    (continuous_ρ_of_isLimit hs hF) n).hom, continuousToOrdinary_hom, restrictClasses_eq]

variable {I J K : Ideal R} (hi : (p : R) ∈ I.radical)
  (hj : (p : R) ∈ J.radical) (hk : (p : R) ∈ K.radical)
  {X Y Z : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}
  [IsAdicComplete I X.V] [IsAdicComplete J Y.V] [IsAdicComplete K Z.V]
  (tx : X.hV3 = I.adicModuleTopology X.V) (ty : Y.hV3 = J.adicModuleTopology Y.V)
  (tz : Z.hV3 = K.adicModuleTopology Z.V)
  (hx : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × X.V ↦ X.ρ q.1 q.2)
  (hy : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × Y.V ↦ Y.ρ q.1 q.2)
  (hz : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × Z.V ↦ Z.ρ q.1 q.2)

theorem adicContinuousToOrdinary_hom_eq (n : ℕ) :
    (adicContinuousToOrdinary p d I hi X tx hx n).hom =
      restrictClasses (toPadic p d) X n := by
  rw [← cancel_epi (continuousInhomogeneousCochainsHomologyIso X hx n).hom,
    adicContinuousToOrdinary_hom, restrictClasses_eq]

theorem adicContinuousToOrdinary_cup (P : TopPairing X Y Z)
    (m n : ℕ) (x : continuousCohomology m X) (y : continuousCohomology n Y) :
    (adicContinuousToOrdinary p d K hk Z tz hz (m + n)).hom (P.cup m n x y) =
      P.restrictedCup (toPadic p d) m n
        ((adicContinuousToOrdinary p d I hi X tx hx m).hom x)
        ((adicContinuousToOrdinary p d J hj Y ty hy n).hom y) := by
  simp only [adicContinuousToOrdinary_hom_eq]
  exact P.restrictClasses_cup (toPadic p d) m n x y

end TauCeti.IntegerLattice
