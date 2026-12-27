/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CochainComplex
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Derived completeness of Koszul cochains

Koszul cochains form the kernel of restriction to subsets of the wrong
cardinality. Products, kernels and cokernels preserve derived completeness,
so no finite generation or regularity assumption on the operators is needed.
-/

public section

namespace TauCeti

open CategoryTheory

universe u w

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}
  (h : IsDerivedComplete I M)

include h in
theorem isDerivedComplete_koszulCochainsInt (ι : Type*) (n : ℤ) :
    IsDerivedComplete I (koszulCochainsInt R ι M n) := by
  let S := {J : Finset ι // (J.card : ℤ) ≠ n}
  let f : (Finset ι → M) →ₗ[R] (S → M) := LinearMap.funLeft R M Subtype.val
  have e : koszulCochainsInt R ι M n = LinearMap.ker f := by
    ext x
    rw [mem_koszulCochainsInt, LinearMap.mem_ker]
    exact ⟨fun hx ↦ funext fun J ↦ hx J.val J.property,
      fun hx J hJ ↦ congrFun hx (⟨J, hJ⟩ : S)⟩
  rw [e]
  exact (IsDerivedComplete.pi (fun _ ↦ h)).ker (IsDerivedComplete.pi (fun _ ↦ h)) f

variable [LinearOrder ι] (D : ι → Module.End R M)
  (hD : Pairwise fun i j ↦ Commute (D i) (D j))

include h in
theorem isDerivedComplete_koszulCochainComplex_homology (n : ℤ) :
    IsDerivedComplete I ((koszulCochainComplex D hD).homology n) := by
  let S := (koszulCochainComplex D hD).sc n
  have h₁ : IsDerivedComplete I S.X₁ := isDerivedComplete_koszulCochainsInt h ι _
  have h₂ : IsDerivedComplete I S.X₂ := isDerivedComplete_koszulCochainsInt h ι _
  have h₃ : IsDerivedComplete I S.X₃ := isDerivedComplete_koszulCochainsInt h ι _
  exact (h₁.quotient_range (h₂.ker h₃ S.g.hom) S.moduleCatToCycles).of_linearEquiv
    S.moduleCatHomologyIso.symm.toLinearEquiv

theorem derivedComplete_koszulCochainComplex {R M ι : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [LinearOrder ι] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {I : Ideal R} (h : IsDerivedComplete I M) (D : ι → Module.End R M)
    (hD : Pairwise fun i j ↦ Commute (D i) (D j)) :
    derivedComplete I (DerivedCategory.Q.obj (koszulCochainComplex D hD)) := by
  rw [derivedComplete_iff_isDerivedComplete_homology]
  intro n
  exact (isDerivedComplete_koszulCochainComplex_homology h D hD n).of_linearEquiv
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app _).toLinearEquiv.symm

end TauCeti
