/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.DerivedPadicKoszul

/-!
# Derived cochains of adic reductions

For a complete adic module, the action differences on the original module
compute the derived inverse limit of continuous cochains of the reductions.
The ideal need only contain a power of the residue prime.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace TopRep.AdicQuotient

variable {R G : Type*} [CommRing R] [TopologicalSpace R] [Monoid G]
  (I : Ideal R) (X : TopRep R G) (ht : X.hV3 = I.adicModuleTopology X.V)

theorem map_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (map I X ht h).hom := by
  intro x
  obtain ⟨y, rfl⟩ := quotientπ_surjective X _ (stable I X m) x
  exact ⟨(proj I X n).hom y, ConcreteCategory.congr_hom
    ((cone I X ht).w (homOfLE h).op) y⟩

theorem isAddPGroup {p : ℕ} (hp : (p : R) ∈ I.radical) (n : ℕ) :
    IsAddPGroup p (obj I X n).V := by
  obtain ⟨e, he⟩ := hp
  exact fun x ↦ ⟨e * n, killed I X he n x⟩

end TopRep.AdicQuotient

namespace TauCeti.IntegerLattice

open TopRep AdicQuotient

universe w z

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  (I : Ideal R) (hp : (p : R) ∈ I.radical)
  (M : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))) [IsAdicComplete I M.V]
  (ht : M.hV3 = I.adicModuleTopology M.V)
  (hM : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × M.V ↦ M.ρ q.1 q.2)
  [HasDerivedCategory.{w} (ModuleTower.{0} R)] [HasDerivedCategory.{z} (ModuleCat.{0} R)]

local notation "T" => continuousCochainsIntTower (diagram I M ht)
  (fun i ↦ continuous_action I M ht hM i.unop)
local notation "Q" => DerivedCategory.Q
local notation "K" => koszulCochainComplex (differences p d M) (commute p d M)

/-- Derived reduction tower comparison for the adic topology. -/
def adicDerivedLimitToKoszul :
    (ModuleTower.derivedLimit R).obj ((Q).obj (T).complexOfTowers) ≅ (Q).obj (K) := by
  have : ∀ i, DiscreteTopology ((diagram I M ht).obj i).V :=
    fun i ↦ discrete I M ht i.unop
  exact derivedLimitToKoszul p d (AdicQuotient.isLimit I M ht)
    (fun i ↦ continuous_action I M ht hM i.unop)
    (fun i ↦ isAddPGroup I M hp i.unop) (fun n ↦ map_surjective I M ht (Nat.le_succ n))

@[reassoc]
theorem adicDerivedLimitToKoszul_π (n : ℕ) :
    (Q).map (continuousKoszulMapInt p d M hM) ≫ (adicDerivedLimitToKoszul p d I hp M ht hM).inv ≫
      ModuleTower.derivedLimitπ (T).complexOfTowers n ≫
      (Q).map ((T).complexOfTowersEvalIso n).hom =
    (Q).map (continuousCochainsIntMap (ContinuousMonoidHom.id _)
      (proj I M n) hM (continuous_action I M ht hM n)) := by
  have : ∀ i, DiscreteTopology ((diagram I M ht).obj i).V :=
    fun i ↦ discrete I M ht i.unop
  exact derivedLimitToKoszul_π p d (AdicQuotient.isLimit I M ht)
    (fun i ↦ continuous_action I M ht hM i.unop)
    (fun i ↦ isAddPGroup I M hp i.unop) (fun k ↦ map_surjective I M ht (Nat.le_succ k)) n

end TauCeti.IntegerLattice
