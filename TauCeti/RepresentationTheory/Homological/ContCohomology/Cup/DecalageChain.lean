/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Extend
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.InhomogeneousChain
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageCycles

/-!
# Continuous cup products on the terms of décalage

The cup product preserves divisibility of differentials. Cancelling the regular
scalar recovers the signed Leibniz rule for the divided differential.
-/

public noncomputable section

namespace TauCeti.TopPairing

open TopRep CategoryTheory HomologicalComplex CochainComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y Z : TopRep.{max v w} k G} {a : k} (P : TopPairing X Y Z)
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)
  (hZ : Continuous fun q : G × Z.V ↦ Z.ρ q.1 q.2)
  (hx : IsSMulRegular X.V a) (hy : IsSMulRegular Y.V a) (hz : IsSMulRegular Z.V a)

local notation "A" => continuousDecalage
local notation "ιX" => decalageCoord (regular_continuousCochains_extend hX hx)
local notation "ιY" => decalageCoord (regular_continuousCochains_extend hY hy)
local notation "ιZ" => decalageCoord (regular_continuousCochains_extend hZ hz)
local notation "M" => P.inhomCup hX hY hZ

private theorem cup_mem (m n : ℕ)
    (x : (A hX hx).X (m : ℤ)) (y : (A hY hy).X (n : ℤ)) :
    ∃ z, ιZ (m + n) z = M m n (ιX m x) (ιY n y) := by
  apply (mem_range_decalageCoord_iff (regular_continuousCochains_extend hZ hz) _ _).mpr
  rw [inhomCup_leibniz, ← smul_decalageCoord_d, ← smul_decalageCoord_d,
    LinearMap.map_smul₂, map_smul, map_smul, smul_comm ((-1 : k) ^ m) a, ← smul_add]
  exact ⟨_, rfl⟩

/-- The continuous cochain pairing restricted to décalage. -/
def decalageCupCochain (m n : ℕ) :
    (A hX hx).X (m : ℤ) →ₗ[k] (A hY hy).X (n : ℤ) →ₗ[k]
      (A hZ hz).X ((m + n : ℕ) : ℤ) := by
  choose f hf using P.cup_mem hX hY hZ hx hy hz m n
  refine LinearMap.mk₂ k f ?_ ?_ ?_ ?_ <;> intros <;>
    apply decalageCoord_injective (regular_continuousCochains_extend hZ hz) (m + n) <;>
    simp only [hf, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

theorem decalageCoord_cup (m n : ℕ)
    (x : (A hX hx).X (m : ℤ)) (y : (A hY hy).X (n : ℤ)) :
    ιZ (m + n) (P.decalageCupCochain hX hY hZ hx hy hz m n x y) =
      M m n (ιX m x) (ιY n y) := by
  unfold decalageCupCochain
  exact (P.cup_mem hX hY hZ hx hy hz m n x y).choose_spec

local notation "B" => P.decalageCupCochain hX hY hZ hx hy hz

theorem decalageCupCochain_leibniz (m n : ℕ)
    (x : (A hX hx).X (m : ℤ)) (y : (A hY hy).X (n : ℤ)) :
    (A hZ hz).d ↑(m + n) ↑(m + n + 1) (B m n x y) =
      ((A hZ hz).XIsoOfEq (congrArg Nat.cast (by omega : m + 1 + n = m + n + 1))).hom
        (B (m + 1) n ((A hX hx).d m ↑(m + 1) x) y) +
      (-1 : k) ^ m • B m (n + 1) x ((A hY hy).d n ↑(n + 1) y) := by
  apply decalageCoord_injective (regular_continuousCochains_extend hZ hz) (m + n + 1)
  have hr : IsSMulRegular ((continuousInhomogeneousCochains Z hZ).X (m + n + 1)) a :=
    fun _ _ h ↦ ContinuousMap.ext fun q ↦ hz (DFunLike.congr_fun h q)
  apply hr
  beta_reduce
  rw [smul_decalageCoord_d, decalageCoord_cup, inhomCup_leibniz, ← smul_decalageCoord_d,
    ← smul_decalageCoord_d, LinearMap.map_smul₂, map_smul, map_smul,
    smul_comm ((-1 : k) ^ m) a, ← smul_add, map_add,
    decalageCoord_cast _ (by omega : m + 1 + n = m + n + 1), map_smul,
    decalageCoord_cup]
  erw [P.decalageCoord_cup hX hY hZ hx hy hz m (n + 1)]

end TauCeti.TopPairing
