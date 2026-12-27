/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DecalageChainMap

/-!
# Projection formulas on divided cochains

A projection formula for coefficient pairings holds on the entire divided complex.
-/

public section

namespace TauCeti.TopPairing

open TopRep CategoryTheory HomologicalComplex CochainComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y : TopRep.{max v w} k G} {a : k} (P : TopPairing X X X) (Q : TopPairing Y Y Y)
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)
  (hx : IsSMulRegular X.V a) (hy : IsSMulRegular Y.V a) (i : X ⟶ Y) (j : Y ⟶ X)

local notation "I" => continuousDecalageMap hX hY hx hy i
local notation "J" => continuousDecalageMap hY hX hy hx j
local notation "M" => decalageCupCochain P hX hX hX hx hx hx
local notation "N" => decalageCupCochain Q hY hY hY hy hy hy
local notation "U" => continuousDecalage hX hx
local notation "V" => continuousDecalage hY hy

theorem decalageCupCochain_projection_left
    (hc : ∀ x y, j (Q.bil (i x) y) = P.bil x (j y)) (m n : ℕ)
    (x : (U).X (m : ℤ)) (y : (V).X (n : ℤ)) :
    (J).f ↑(m + n) (N m n ((I).f m x) y) = M m n x ((J).f n y) := by
  apply decalageCoord_injective (regular_continuousCochains_extend hX hx) (m + n)
  apply ContinuousMap.ext
  intro t
  rw [decalageCoord_map, decalageCoord_cup, decalageCoord_cup, inhomCup_eval,
    inhomCup_eval, decalageCoord_map, decalageCoord_map, hc, hom_comm_apply]

theorem decalageCupCochain_projection_right
    (hc : ∀ x y, j (Q.bil x (i y)) = P.bil (j x) y) (m n : ℕ)
    (x : (V).X (m : ℤ)) (y : (U).X (n : ℤ)) :
    (J).f ↑(m + n) (N m n x ((I).f n y)) = M m n ((J).f m x) y := by
  apply decalageCoord_injective (regular_continuousCochains_extend hX hx) (m + n)
  apply ContinuousMap.ext
  intro t
  rw [decalageCoord_map, decalageCoord_cup, decalageCoord_cup, inhomCup_eval,
    inhomCup_eval, decalageCoord_map, decalageCoord_map, ← hom_comm_apply, hc]

end TauCeti.TopPairing
