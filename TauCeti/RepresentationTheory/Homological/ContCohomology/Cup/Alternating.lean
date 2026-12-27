/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DecalageClasses
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Evaluation
public import TauCeti.RingTheory.KoszulComplex.AlternatingProduct

/-!
# Evaluation of continuous cup products on commuting elements

The prefix in the Alexander–Whitney formula becomes the action of the
first subset of directions. The same identity holds for the cochain
pairing on principal décalage.
-/

public section

namespace TauCeti.TopPairing

open TopRep CochainComplex TauCeti.ExteriorAlgebra

variable {ι k G : Type} [LinearOrder ι] [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y Z : TopRep.{0} k G} (P : TopPairing X Y Z)
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)
  (hZ : Continuous fun q : G × Z.V ↦ Z.ρ q.1 q.2)
  (g : ι → G) (hg : Pairwise fun i j ↦ Commute (g i) (g j))

theorem alternatingEval_inhomCup (m n : ℕ) (x : C(Fin m → G, X.V)) (y : C(Fin n → G, Y.V))
    (J : Finset ι) :
    alternatingEval g (m + n) (P.inhomCup hX hY hZ m n x y) J =
      ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
        P.bil (alternatingEval g m x (J \ T))
          (Y.ρ ((J \ T).noncommProd g (hg.set_pairwise _)) (alternatingEval g n y T)) := by
  let B : X.V →+ Y.V →+ Z.V := AddMonoidHom.mk' (fun a ↦ (P.bil a).toAddMonoidHom)
    (by intro a b; ext; simp)
  have e := funext (P.inhomCup_eval hX hY hZ m n x y)
  rw [e]
  exact alternatingEval_cup g hg B (fun a ↦ (Y.ρ a).toLinearMap.toAddMonoidHom) x y J

variable {a : k} (hx : IsSMulRegular X.V a) (hy : IsSMulRegular Y.V a)
  (hz : IsSMulRegular Z.V a)

local notation "ιX" => decalageCoord (regular_continuousCochains_extend hX hx)
local notation "ιY" => decalageCoord (regular_continuousCochains_extend hY hy)
local notation "ιZ" => decalageCoord (regular_continuousCochains_extend hZ hz)

theorem alternatingEval_decalageCup (m n : ℕ) (x : (continuousDecalage hX hx).X (m : ℤ))
    (y : (continuousDecalage hY hy).X (n : ℤ)) (J : Finset ι) :
    alternatingEval g (m + n)
      (ιZ (m + n) (P.decalageCupCochain hX hY hZ hx hy hz m n x y)) J =
      ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
        P.bil (alternatingEval g m (ιX m x) (J \ T))
          (Y.ρ ((J \ T).noncommProd g (hg.set_pairwise _))
            (alternatingEval g n (ιY n y) T)) := by
  rw [decalageCoord_cup]
  exact P.alternatingEval_inhomCup hX hY hZ g hg m n _ _ J

end TauCeti.TopPairing
