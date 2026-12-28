/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.LatticePair

/-!
# Rank-one étale and de Rham lattice pairs

A trivialization of the étale module sends the lattice to a principal fractional ideal of
`B_dR⁺`. Writing a generator as a unit times a power of a fixed uniformizer gives the normal
form `(ℤ_p, ξⁿ B_dR⁺)`, the rank-one case on the lattice side of the comparison of Bhatt,
Morrow and Scholze, *Integral p-adic Hodge theory*, Theorem 4.28.
-/

public section

open CategoryTheory TensorProduct
open Ideal (span)
open scoped BDeRham TauCeti.Perfectoid.ACris

namespace TauCeti.BDeRhamLatticePair

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- Every rank-one pair is isomorphic to the line of some integral power of a chosen
uniformizer of `B_dR⁺`, viewed as a unit of `B_dR`. -/
theorem exists_iso_line_zpow {ξ : BDeRhamPlus R p} (hξ : Irreducible ξ)
    {u : (BDeRham R p)ˣ} (hu : (u : BDeRham R p) = algebraMap (BDeRhamPlus R p) (BDeRham R p) ξ)
    (X : BDeRhamLatticePair.{0} p R) (hX : Module.finrank ℤ_[p] X = 1) :
    ∃ n : ℤ, Nonempty (X ≅ LatticePair.line ℤ_[p] (BDeRhamPlus R p) (u ^ n)) := by
  let : Field (BDeRham R p) := IsFractionRing.toField (BDeRhamPlus R p)
  let e : X ≃ₗ[ℤ_[p]] ℤ_[p] :=
    LinearEquiv.ofFinrankEq _ _ (hX.trans (Module.finrank_self _).symm)
  let E := e.baseChange ℤ_[p] (BDeRham R p) _ _
  let r := AlgebraTensorModule.rid ℤ_[p] (BDeRham R p) (BDeRham R p)
  obtain ⟨x, hx, hgen⟩ :=
    (finrank_eq_one_iff' (K := BDeRhamPlus R p) (V := X.lattice)).mp
      ((LatticePair.finrank_lattice X).trans hX)
  have hL : X.lattice = Submodule.span (BDeRhamPlus R p) {x.val} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr x.property)
    intro y hy
    obtain ⟨a, ha⟩ := hgen ⟨y, hy⟩
    exact Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
  have hv : r (E x.val) ≠ 0 := by
    rw [r.map_ne_zero_iff, E.map_ne_zero_iff]
    exact fun h ↦ hx (Subtype.ext h)
  obtain ⟨n, a, ha⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hξ hv
  have hw : E x.val = a • (((u ^ n : (BDeRham R p)ˣ) : BDeRham R p) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])) := by
    apply r.injective
    rw [ha, Units.val_zpow_eq_zpow_val, hu, Units.smul_def, Units.smul_def, smul_tmul']
    exact (one_smul ℤ_[p] _).symm
  refine ⟨n, ⟨LatticePair.isoMk (X := X) (Y := LatticePair.line ℤ_[p] (BDeRhamPlus R p) (u ^ n))
    e (LatticePair.baseChange_mem_lattice_iff_of_map_eq (X := X)
      (Y := LatticePair.line ℤ_[p] (BDeRhamPlus R p) (u ^ n)) e ?_)⟩⟩
  rw [hL, Submodule.map_span, Set.image_singleton, LatticePair.lattice_line]
  change Submodule.span (BDeRhamPlus R p) {E x.val} = _
  rw [hw, Submodule.span_singleton_group_smul_eq]

end TauCeti.BDeRhamLatticePair
