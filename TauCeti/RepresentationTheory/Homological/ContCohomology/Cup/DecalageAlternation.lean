/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DecalageClasses
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Evaluation

/-!
# Alternating evaluation of divided two-cocycles

Evaluation on the difference of two ordered pairs of commuting elements
annihilates divided boundaries when both elements act trivially. This gives
a test on cohomology with no division by two.
-/

public noncomputable section

namespace TopRep

open CategoryTheory HomologicalComplex CochainComplex ComplexShape

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep.{max v w} k G} {a : k}
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (hx : IsSMulRegular X.V a)
  {s t : G} (hst : Commute s t) (hs : ∀ x, X.ρ s x = x) (ht : ∀ x, X.ρ t x = x)

local notation "A" => continuousDecalage hX hx
local notation "ι" => decalageCoord (regular_continuousCochains_extend hX hx) 2

private def altEval (s t : G) : (A).cycles 2 →ₗ[k] X.V where
  toFun z := ι ((A).iCycles 2 z) ![s, t] - ι ((A).iCycles 2 z) ![t, s]
  map_add' x y := by simp only [map_add, add_apply]; abel
  map_smul' r x := by simp only [map_smul, smul_apply, smul_sub, RingHom.id_apply]

/-- Alternating evaluation at a commuting pair acting trivially on coefficients. -/
def decalageAlt (hst : Commute s t) (hs : ∀ x, X.ρ s x = x) (ht : ∀ x, X.ρ t x = x) :
    (A).homology 2 →ₗ[k] X.V := by
  refine LinearMap.liftOfSurjective (f := ((A).homologyπ 2).hom)
    ((A).moduleCat_homologyπ_surjective 2) ⟨altEval hX hx s t, ?_⟩
  intro z hz
  obtain ⟨w, hw⟩ := ((A).moduleCat_homologyπ_eq_zero_iff_exists_d_eq
    (show (up ℤ).prev 2 = 1 by simp) z).mp hz
  change ι ((A).iCycles 2 z) ![s, t] - ι ((A).iCycles 2 z) ![t, s] = 0
  rw [← hw, sub_eq_zero]
  apply hx
  have he := smul_decalageCoord_d (regular_continuousCochains_extend hX hx) 1 w
  refine (DFunLike.congr_fun he ![s, t]).trans
    (Eq.trans ?_ (DFunLike.congr_fun he ![t, s]).symm)
  rw [continuousInhomogeneousCochains_d_one_apply, continuousInhomogeneousCochains_d_one_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs, ht, hst.eq]
  abel

theorem decalageAlt_π (z : (A).cycles 2) :
    decalageAlt hX hx hst hs ht ((A).homologyπ 2 z) =
      ι ((A).iCycles 2 z) ![s, t] - ι ((A).iCycles 2 z) ![t, s] := by
  erw [decalageAlt, LinearMap.equivOfSurjective_apply]
  rfl

/-- Evaluate a divided one-cocycle on a group element. -/
def decalageOneValue (s : G) : (A).cycles 1 →ₗ[k] X.V where
  toFun z := decalageCoord (regular_continuousCochains_extend hX hx) 1
    ((A).iCycles 1 z) (fun _ ↦ s)
  map_add' x y := by simp only [map_add, add_apply]
  map_smul' r x := by simp only [map_smul, smul_apply, RingHom.id_apply]

theorem decalageOneValue_apply (s : G) (x : (A).cycles 1) :
    decalageOneValue hX hx s x = decalageCoord (regular_continuousCochains_extend hX hx) 1
      ((A).iCycles 1 x) (fun _ ↦ s) := (rfl)

variable [LocallyCompactSpace G] (P : TauCeti.TopPairing X X X)

/-- Alternation of a cup of divided one-cocycles is the signed two-term product. -/
theorem decalageAlt_cup (x y : (A).cycles 1) :
    decalageAlt hX hx hst hs ht
      (P.decalageCup hX hX hX hx hx hx 1 1 ((A).homologyπ 1 x) ((A).homologyπ 1 y)) =
    P.bil (decalageOneValue hX hx s x) (decalageOneValue hX hx t y) -
      P.bil (decalageOneValue hX hx t x) (decalageOneValue hX hx s y) := by
  erw [P.decalageCup_homologyπ hX hX hX hx hx hx 1 1, decalageAlt_π,
    P.iCycles_decalageCupCycles hX hX hX hx hx hx 1 1 x y,
    P.decalageCoord_cup hX hX hX hx hx hx 1 1, P.inhomCup_eval, P.inhomCup_eval]
  have hm (s t : G) : Fin.partialProd ![s, t] ⟨1, by decide⟩ = s :=
    (Fin.partialProd_succ ![s, t] 0).trans (by
      rw [Fin.castSucc_zero, Fin.partialProd_zero, one_mul]; rfl)
  have hf (s t : G) : ![s, t] ∘ Fin.castAdd 1 = fun _ : Fin 1 ↦ s := by
    funext i
    fin_cases i
    rfl
  have hg (s t : G) : ![s, t] ∘ Fin.natAdd 1 = fun _ : Fin 1 ↦ t := by
    funext i
    fin_cases i
    rfl
  erw [hm, hm, hf, hf, hg, hg, hs, ht]
  rfl

end TopRep
