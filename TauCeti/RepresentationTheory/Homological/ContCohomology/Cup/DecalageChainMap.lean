/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DecalageChain
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Evaluation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.SplitWeights

/-!
# Naturality on the terms of the continuous décalage complex

An equivariant morphism of pairings respects the divided cochain product strictly.
-/

public section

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
variable {X' Y' Z' : TopRep.{max v w} k G}
  (hX' : Continuous fun q : G × X'.V ↦ X'.ρ q.1 q.2)
  (hY' : Continuous fun q : G × Y'.V ↦ Y'.ρ q.1 q.2)
  (hZ' : Continuous fun q : G × Z'.V ↦ Z'.ρ q.1 q.2)
  (hx' : IsSMulRegular X'.V a) (hy' : IsSMulRegular Y'.V a) (hz' : IsSMulRegular Z'.V a)

local notation "D" => continuousDecalageMap

omit [LocallyCompactSpace G] in
theorem decalageCoord_map (f : X ⟶ X') (n : ℕ) (x : (A hX hx).X (n : ℤ))
    (t : Fin n → G) :
    (decalageCoord (regular_continuousCochains_extend hX' hx') n ((D hX hX' hx hx' f).f n x)) t =
      f (decalageCoord (regular_continuousCochains_extend hX hx) n x t) := by
  unfold continuousDecalageMap
  rw [decalageCoord_apply, principalDecalageMap_f_apply, extendMap_f _ embeddingUpNat
    (i := n) (i' := n) rfl, ModuleCat.comp_apply, ModuleCat.comp_apply,
    Iso.inv_hom_id_apply, decalageCoord_apply]
  exact continuousInhomogeneousCochainsMap_f_apply (.id G) f hX hX' n _ t

theorem decalageCupCochain_map (Q : TopPairing X' Y' Z')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (hc : ∀ x y, h (P.bil x y) = Q.bil (f x) (g y)) (m n : ℕ)
    (x : (A hX hx).X (m : ℤ)) (y : (A hY hy).X (n : ℤ)) :
    (D hZ hZ' hz hz' h).f ↑(m + n) (P.decalageCupCochain hX hY hZ hx hy hz m n x y) =
      Q.decalageCupCochain hX' hY' hZ' hx' hy' hz' m n
        ((D hX hX' hx hx' f).f m x) ((D hY hY' hy hy' g).f n y) := by
  apply decalageCoord_injective (regular_continuousCochains_extend hZ' hz') (m + n)
  apply ContinuousMap.ext
  intro t
  rw [decalageCoord_map, decalageCoord_cup, decalageCoord_cup, inhomCup_eval,
    inhomCup_eval, decalageCoord_map, decalageCoord_map, hc]
  rw [hom_comm_apply]

end TauCeti.TopPairing
