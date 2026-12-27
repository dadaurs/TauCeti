/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CochainComplex
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Koszul cohomology of zero operators

For zero operators the cochain differential vanishes, so the cohomology
is the module of exterior forms with values in the coefficients. The
comparison evaluates a representative on the ordered basis wedges.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory HomologicalComplex

universe u

variable {R V ι M : Type u} [CommRing R] [LinearOrder ι] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] (b : Module.Basis ι R V) (q : ℕ)

/-- Interpret a homogeneous Koszul cochain as a form on a based module. -/
def koszulExteriorForm : koszulCochains R ι M q ≃ₗ[R] ((⋀[R]^q V) →ₗ[R] M) where
  toFun x := (b.exteriorPower q).constr R (fun s ↦ x.val s.val)
  invFun f :=
    ⟨fun J ↦ if h : J.card = q then f (b.exteriorPower q ⟨J, h⟩) else 0,
      mem_koszulCochains.mpr fun J h ↦ dite_eq_right h⟩
  left_inv x := by
    apply Subtype.ext
    funext J
    dsimp only
    by_cases h : J.card = q
    · rw [dite_eq_left h, Module.Basis.constr_basis]
    · rw [dite_eq_right h, mem_koszulCochains.mp x.property J h]
  right_inv f := by
    apply (b.exteriorPower q).ext
    intro J
    simp only [Module.Basis.constr_basis]
    rw [dite_eq_left (show J.val.card = q from J.property)]
  map_add' x y := by
    apply (b.exteriorPower q).ext
    intro s
    simp only [LinearMap.add_apply, Module.Basis.constr_basis]
    rfl
  map_smul' r x := by
    apply (b.exteriorPower q).ext
    intro s
    simp only [LinearMap.smul_apply, Module.Basis.constr_basis]
    rfl

@[simp]
theorem koszulExteriorForm_apply (x : koszulCochains R ι M q) (s : Set.powersetCard ι q) :
    koszulExteriorForm b q x (exteriorPower.ιMulti_family R q b s) = x.val s.val := by
  rw [← exteriorPower.coe_basis]
  exact (b.exteriorPower q).constr_basis R (fun J ↦ x.val J.val) s

variable (R ι M) in
/-- The Koszul complex with trivial operators. -/
abbrev zeroOperatorKoszul :=
  koszulCochainComplex (fun _ : ι ↦ (0 : Module.End R M)) (fun _ _ _ ↦ Commute.zero_left _)

local notation "K" => zeroOperatorKoszul R ι M

theorem zeroOperatorKoszul_d (i j : ℤ) : (K).d i j = 0 := by
  by_cases h : i + 1 = j
  · ext x
    apply Subtype.ext
    funext s
    erw [koszulCochainComplex_d_apply _ _ h]
    simp
    rfl
  · exact (K).shape i j h

/-- Cohomology of zero operators is the cochain module itself. -/
def zeroOperatorHomology (n : ℤ) : (K).homology n ≅ (K).X n :=
  ((K).isoHomologyπ _ n rfl (zeroOperatorKoszul_d _ _)).symm ≪≫
    (K).iCyclesIso n _ rfl (zeroOperatorKoszul_d _ _)

/-- Exterior forms with coefficients compute cohomology in every nonnegative degree. -/
def zeroOperatorExterior :
    (K).homology (q : ℤ) ≅ ModuleCat.of R ((⋀[R]^q V) →ₗ[R] M) :=
  zeroOperatorHomology _ ≪≫
    ((LinearEquiv.ofEq _ _ (koszulCochainsInt_natCast (R := R) (ι := ι) (M := M) q)).trans
      (koszulExteriorForm b q)).toModuleIso

@[reassoc]
theorem homologyπ_zeroOperatorHomology (n : ℤ) :
    (K).homologyπ n ≫ (zeroOperatorHomology n).hom = (K).iCycles n := by
  simp [zeroOperatorHomology]

theorem zeroOperatorExterior_apply (x : (K).homology (q : ℤ)) (s : Set.powersetCard ι q) :
    (zeroOperatorExterior b q).hom x (exteriorPower.ιMulti_family R q b s) =
      ((zeroOperatorHomology (q : ℤ)).hom x).val s.val := by
  exact koszulExteriorForm_apply b q
    (LinearEquiv.ofEq _ _ (koszulCochainsInt_natCast q)
      ((zeroOperatorHomology (q : ℤ)).hom x)) s

theorem zeroOperatorExterior_cycle (x : (K).cycles (q : ℤ)) (s : Set.powersetCard ι q) :
    (zeroOperatorExterior b q).hom ((K).homologyπ (q : ℤ) x)
        (exteriorPower.ιMulti_family R q b s) =
      ((K).iCycles (q : ℤ) x).val s.val := by
  rw [zeroOperatorExterior_apply, ← ModuleCat.comp_apply, homologyπ_zeroOperatorHomology]

end TauCeti
