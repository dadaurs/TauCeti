/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DecalageChain
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Decalage

/-!
# Computing products of classes after décalage

The pairing descended from continuous cohomology agrees on representatives
with the restriction of the Alexander–Whitney product to the divided complex.
-/

public noncomputable section

namespace TauCeti.TopPairing

open TopRep CategoryTheory HomologicalComplex CochainComplex ComplexShape

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y Z : TopRep.{max v w} k G} {a : k} (P : TopPairing X Y Z)
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)
  (hZ : Continuous fun q : G × Z.V ↦ Z.ρ q.1 q.2)
  (hx : IsSMulRegular X.V a) (hy : IsSMulRegular Y.V a) (hz : IsSMulRegular Z.V a)

local notation "A" => continuousDecalage
local notation "K" => continuousInhomogeneousCochains
local notation "ιX" => decalageCoord (regular_continuousCochains_extend hX hx)

/-- Décalage does not change the module of cocycles. -/
def decalageCycleIso (n : ℕ) : (A hX hx).cycles (n : ℤ) ≅ (K X hX).cycles n :=
  principalDecalageCyclesIso a (regular_continuousCochains_extend hX hx) n ≪≫
    (K X hX).extendCyclesIso embeddingUpNat (j := n) (j' := n) rfl

omit [LocallyCompactSpace G] in
theorem decalageCycleIso_val (n : ℕ) (x : (A hX hx).cycles (n : ℤ)) :
    (K X hX).iCycles n ((decalageCycleIso hX hx n).hom x) =
      ιX n ((A hX hx).iCycles n x) := by
  rw [decalageCycleIso, Iso.trans_hom, ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    extendCyclesIso_hom_iCycles, ModuleCat.comp_apply,
    iCycles_principalDecalageCyclesIso_hom_apply, decalageCoord_apply]

theorem toDecalage_cycle (n : ℕ) (x : (A hX hx).cycles (n : ℤ)) :
    toDecalage hX hx n ((continuousInhomogeneousCochainsHomologyIso X hX n).hom
      ((K X hX).homologyπ n ((decalageCycleIso hX hx n).hom x))) =
        (A hX hx).homologyπ n x := by
  refine Eq.trans ?_ (toDecalage_extended_cycle hX hx n x)
  congr 1
  rw [decalageCycleIso, extendedContinuousHomologyIso_hom, Iso.trans_hom,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ← ModuleCat.comp_apply
      _ ((K X hX).extendHomologyIso embeddingUpNat (j := n) (j' := n) rfl).hom,
    homologyπ_extendHomologyIso_hom, ModuleCat.comp_apply]

local notation "B" => P.decalageCupCochain hX hY hZ hx hy hz

/-- A cocycle representative for the product after décalage. -/
def decalageCupCycles (m n : ℕ) (x : (A hX hx).cycles (m : ℤ))
    (y : (A hY hy).cycles (n : ℤ)) : (A hZ hz).cycles ↑(m + n) :=
  (A hZ hz).moduleCatCyclesMk
    (B m n ((A hX hx).iCycles m x) ((A hY hy).iCycles n y)) ↑(m + n + 1) (by simp) (by
      rw [decalageCupCochain_leibniz, moduleCat_d_iCycles_apply, moduleCat_d_iCycles_apply,
        LinearMap.map_zero₂, map_zero, map_zero, smul_zero, add_zero])

theorem decalageCup_homologyπ (m n : ℕ) (x : (A hX hx).cycles (m : ℤ))
    (y : (A hY hy).cycles (n : ℤ)) :
    P.decalageCup hX hY hZ hx hy hz m n
      ((A hX hx).homologyπ m x) ((A hY hy).homologyπ n y) =
        (A hZ hz).homologyπ ↑(m + n) (P.decalageCupCycles hX hY hZ hx hy hz m n x y) := by
  rw [← toDecalage_cycle hX hx m, ← toDecalage_cycle hY hy n, decalageCup_toDecalage,
    ← toDecalage_cycle hZ hz (m + n)]
  apply congrArg
  apply cup_inhomogeneous_classes
  rw [decalageCycleIso_val, decalageCycleIso_val, decalageCycleIso_val,
    decalageCupCycles, iCycles_moduleCatCyclesMk, decalageCoord_cup]

theorem iCycles_decalageCupCycles (m n : ℕ) (x : (A hX hx).cycles (m : ℤ))
    (y : (A hY hy).cycles (n : ℤ)) :
    (A hZ hz).iCycles ↑(m + n) (P.decalageCupCycles hX hY hZ hx hy hz m n x y) =
      B m n ((A hX hx).iCycles m x) ((A hY hy).iCycles n y) := by
  rw [decalageCupCycles, iCycles_moduleCatCyclesMk]

end TauCeti.TopPairing
