/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFlatGradesReduction

/-!
# Completion units for finite Nygaard quotients

A Frobenius preimage of the prism generator to the power `n` kills the
`n`-th quotient. After reduction modulo the `m`-th power of the prime, the
`(m+n)`-th power of the ideal of definition therefore acts trivially.
Combining this bound with Tor vanishing compares derived extension with
its completion at every finite level.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : A →+* B) {I : Ideal A} {J : Ideal B} (hJ : J.FG) (hIJ : I.map f = J)

include hIJ in
/-- An annihilator bound and a Tor calculation suffice to remove completion. -/
theorem isIso_unit_extend_of_isGE (X : ModuleCat.{u} A)
    (hge : ((transport (derivedExtendScalars f)).obj X).IsGE 0)
    {m : ℕ} (ha : I ^ m ≤ Module.annihilator A X) :
    IsIso ((derivedCompletionUnit J hJ).app ((transport (derivedExtendScalars f)).obj X)) := by
  let Y := (transport (derivedExtendScalars f)).obj X
  have hle : Y.IsLE 0 := isLE_derivedExtendScalars f _ 0 inferInstance
  let c := isoSingleFunctorHomology Y 0 ≪≫
    (singleFunctor _ 0).mapIso (homologyZeroDerivedExtendScalarsSingleIso f X)
  have hb : J ^ m ≤ Module.annihilator B ((ModuleCat.extendScalars f).obj X) := by
    rw [← hIJ, ← Ideal.map_pow]
    exact map_le_annihilator_extendScalars f _ ha
  exact (isIso_derivedCompletionUnit_app_iff J hJ _).mpr
    ((derivedComplete J).prop_of_iso c.symm
      (derivedComplete_singleFunctor_of_pow_le_annihilator hb 0))

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Orientation

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R A : Type u} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P₀ : Prism p R} {P : Prism p A}
  (hR : DeltaRing.IsPerfect p R) (d : P₀.Orientation)

local notation "φ" => DeltaRing.frobenius p A

include hR d in
/-- An explicit uniform bound in the two filtration indices. -/
theorem pow_le_annihilator_quotient_mod_pow (i : Hom P₀ P) (n m : ℕ) :
    (span {(p : A)} ⊔ P.ideal) ^ (m + n) ≤
      Module.annihilator A (QuotSMulTop ((p : A) ^ m) (A ⧸ fil φ P.ideal n)) := by
  obtain ⟨e, he⟩ := Hom.exists_frobenius_preimage hR d i
  have he' : e ^ n ∈ Module.annihilator A (A ⧸ fil φ P.ideal n) := by
    rw [Ideal.annihilator_quotient, (d.map i).ideal_eq, mem_fil_span_singleton_iff,
      map_pow, he]
  refine (Ideal.pow_right_mono ((d.map i).le_sup_preimage he) _).trans
    (Ideal.sup_pow_add_le_pow_sup_pow.trans ?_)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  refine sup_le ((span_singleton_le_iff_mem _).mpr (QuotSMulTop.mem_annihilator _ _))
    ((span_singleton_le_iff_mem _).mpr (Module.mem_annihilator.mpr ?_))
  intro z
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [← map_smul, Module.mem_annihilator.mp he', map_zero]

end TauCeti.Prism.Orientation

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R A B C L : Type u}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing L]
  [DeltaRing p R] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) {i : Hom P₀ P} (hR : DeltaRing.IsPerfect p R)
  (d : P₀.Orientation) (ht : P.IsTransversal)
  {q : A →+* C} {g : L →+* C} {Z : ModuleCat.{u} L}
  (sq : DiscreteFibre f.toRingHom q g Z) (hflat : (d.map i).FlatDividedFibre q g)

local notation "φ" => DeltaRing.frobenius p A
local notation "X" n => (A ⧸ fil φ P.ideal n)
local notation "hJ" => Submodule.FG.sup (Submodule.fg_span_singleton (p : B)) Q.fg_ideal
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "D" => transport (derivedExtendScalars f.toRingHom)

include hR ht sq hflat in
/-- Completing the derived tensor of a finite quotient reduction has no effect. -/
theorem isIso_unit_quotient_mod_pow_of_fibre (n m : ℕ) :
    IsIso ((derivedCompletionUnit J hJ).app
      ((D).obj (.of A (QuotSMulTop ((p : A) ^ m) (X n))))) :=
  isIso_unit_extend_of_isGE f.toRingHom hJ f.map_completionIdeal _
    ((d.map i).isGE_extend_quotient_mod_pow ht sq hflat n m)
    (d.pow_le_annihilator_quotient_mod_pow hR i n m)

include hR ht sq hflat in
/-- Discreteness from below for completed transport of every quotient reduced
modulo the prime. -/
theorem isGE_completed_reduced_quotient_of_fibre (n : ℕ) :
    ((transport f.completedExtension).obj (.of A (QuotSMulTop (p : A) (X n)))).IsGE 0 := by
  have he := f.isIso_unit_quotient_mod_pow_of_fibre hR d ht sq hflat n 1
  rw [pow_one] at he
  have := (d.map i).isGE_extend_reduced_quotient ht sq hflat n
  let c : (D).obj (.of A (QuotSMulTop (p : A) (X n))) ≅
      (transport f.completedExtension).obj (.of A (QuotSMulTop (p : A) (X n))) :=
    asIso ((derivedCompletionUnit J hJ).app ((D).obj (.of A (QuotSMulTop (p : A) (X n)))))
  exact t.isGE_of_iso c 0

end TauCeti.Prism.Hom
