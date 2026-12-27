/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.DecalageAlternation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageOne

/-!
# Alternating coordinates of divided p-adic lattice cups

For a trivial action the degree-one comparison is evaluation on generators.
On products of degree-one classes the same coordinates give the alternating
two-term formula in degree two.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Multiplicative HomologicalComplex CochainComplex TauCeti.TopPairing

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R]
  {X : TopRep R (Multiplicative (ι → ℤ_[p]))}
  (hX : Continuous fun q : Multiplicative (ι → ℤ_[p]) × X.V ↦ X.ρ q.1 q.2)
  (ht : ∀ g x, X.ρ g x = x) {a : R} (ha : IsSMulRegular X.V a)

local notation "A" => continuousDecalage hX ha
local notation "e[" i "]" => ofAdd (Pi.single i (1 : ℤ_[p]))

/-- Evaluate a divided degree-two class on an ordered coordinate pair. -/
def padicDecalageAlt (i j : ι) : (A).homology 2 →ₗ[R] X.V :=
  decalageAlt hX ha (Commute.all e[i] e[j]) (ht _) (ht _)

omit [Finite ι] in
theorem padicDecalageAlt_π (i j : ι) (x : (A).cycles 2) :
    padicDecalageAlt hX ht ha i j ((A).homologyπ 2 x) =
      decalageCoord (regular_continuousCochains_extend hX ha) 2
        ((A).iCycles 2 x) ![e[i], e[j]] -
      decalageCoord (regular_continuousCochains_extend hX ha) 2
        ((A).iCycles 2 x) ![e[j], e[i]] :=
  by rw [padicDecalageAlt, decalageAlt_π]

variable [IsAdicComplete (Ideal.span {(p : R)}) R] [T2Space X.V]
  (hR : t = (Ideal.span {(p : R)}).adicTopology)

local notation "E" => continuousDecalageOneEquiv hX ht hR ha

theorem continuousDecalageOneEquiv_π (x : (A).cycles 1) (i : ι) :
    E ((A).homologyπ 1 x) i = decalageOneValue hX ha e[i] x := by
  rw [continuousDecalageOneEquiv_apply, continuousDecalageOneIso_inv_π,
    ← ModuleCat.comp_apply, extendCyclesIso_hom_iCycles, ModuleCat.comp_apply,
    iCycles_principalDecalageCyclesIso_hom_apply]
  rw [decalageOneValue_apply, decalageCoord_apply]

theorem padicDecalageAlt_cup (P : TauCeti.TopPairing X X X)
    (x y : (A).homology 1) (i j : ι) :
    padicDecalageAlt hX ht ha i j (P.decalageCup hX hX hX ha ha ha 1 1 x y) =
      P.bil (E x i) (E y j) - P.bil (E x j) (E y i) := by
  obtain ⟨x, rfl⟩ := (A).moduleCat_homologyπ_surjective 1 x
  obtain ⟨y, rfl⟩ := (A).moduleCat_homologyπ_surjective 1 y
  simp only [continuousDecalageOneEquiv_π, padicDecalageAlt, decalageAlt_cup]

end TopRep
