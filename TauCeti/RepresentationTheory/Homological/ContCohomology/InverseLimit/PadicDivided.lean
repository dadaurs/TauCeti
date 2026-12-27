/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicKoszulInt
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Decalage
public import TauCeti.RingTheory.KoszulComplex.Decalage

/-!
# Dividing the p-adic Koszul comparison

Suppose a acts regularly on the coefficient module and every coordinate
difference is a times a commuting endomorphism. The principal décalage
of continuous cochains maps to the Koszul complex of those endomorphisms
by the same alternating evaluation on cochains.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory ComplexShape HomologicalComplex CochainComplex TopRep

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  (M : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p])))
  (hM : Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × M.V ↦ M.ρ q.1 q.2)
  {a : R} (ha : IsSMulRegular M.V a)
  (D : Fin d → Module.End R M.V) (hD : Pairwise fun i j ↦ Commute (D i) (D j))
  (he : ∀ i, differences p d M i = a • D i)

local notation "C₁" => continuousInhomogeneousCochains M hM
local notation "C₂" => HomologicalComplex.extend (C₁) embeddingUpNat

/-- Signed evaluation from principal décalage to divided Koszul cochains. -/
def continuousDividedMap :
    principalDecalage (C₂) a (isSMulRegular_extend _ _ (regular_inhomogeneous M hM ha)) ⟶
      koszulCochainComplex D hD :=
  principalDecalageMap (isSMulRegular_extend _ _ (regular_inhomogeneous M hM ha))
    (isSMulRegular_koszulCochainComplex_X _ (commute p d M) ha)
    (continuousKoszulMapInt p d M hM) ≫
      (principalDecalageKoszulCochainComplexIso ha (commute p d M) D he hD).hom

theorem continuousDividedMap_apply (n : ℕ) (x : decalageSubmodule (C₂) a (n : ℤ))
    (J : Finset (Fin d)) :
    ((continuousDividedMap p d M hM ha D hD he).f (n : ℤ) x).val J =
      alternatingEval (padicDirection p d) n
        (((C₁).extendXIso embeddingUpNat (i := n) rfl).hom x.val) J := by
  unfold continuousDividedMap
  erw [comp_f, ModuleCat.comp_apply, principalDecalageKoszulCochainComplexIso_hom_f_apply,
    principalDecalageMap_f_apply]
  exact continuousKoszulMapInt_apply p d M hM n x.val J

theorem quasiIso_continuousDividedMap (h : QuasiIso (continuousKoszulMap p d M hM)) :
    QuasiIso (continuousDividedMap p d M hM ha D hD he) := by
  have := quasiIso_continuousKoszulMapInt p d M hM h
  unfold continuousDividedMap
  infer_instance

theorem quasiIso_continuousDividedMap_adic (I : Ideal R) (hp : (p : R) ∈ I.radical)
    [IsAdicComplete I M.V] (ht : M.hV3 = I.adicModuleTopology M.V) :
    QuasiIso (continuousDividedMap p d M hM ha D hD he) :=
  quasiIso_continuousDividedMap p d M hM ha D hD he
    (quasiIso_continuousKoszulMap_adic p d I hp M ht hM)

theorem quasiIso_continuousDividedMap_of_isLimit
    {X : ℕᵒᵖ ⥤ TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}
    {s : Limits.Cone X} (hs : Limits.IsLimit s) [∀ i, DiscreteTopology (X.obj i).V]
    (hX : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (X.obj i).V ↦
      (X.obj i).ρ q.1 q.2)
    (hp : ∀ i, IsAddPGroup p (X.obj i).V) (ha : IsSMulRegular s.pt.V a)
    (D : Fin d → Module.End R s.pt.V) (hD : Pairwise fun i j ↦ Commute (D i) (D j))
    (he : ∀ i, differences p d s.pt i = a • D i) :
    QuasiIso (continuousDividedMap p d s.pt (continuous_ρ_of_isLimit hs hX) ha D hD he) :=
  quasiIso_continuousDividedMap p d s.pt _ ha D hD he
    (quasiIso_continuousKoszulMap_of_isLimit p d hs hX hp)

end TauCeti.IntegerLattice
