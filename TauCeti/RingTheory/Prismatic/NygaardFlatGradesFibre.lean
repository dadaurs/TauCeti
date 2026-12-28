/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFibreTransport
public import TauCeti.RingTheory.Prismatic.NygaardFlatGradesPowers

/-!
# A discrete fibre controls every finite reduction

Consider a module killed by the second parameter and regular for the first.
Relative flatness modulo the first parameter eliminates all higher Tor at each
power. The ordinary tensors are killed by powers of the ideal of completion,
so the unit into derived completion is already invertible at each finite level.
This gives compatible comparisons starting from uncompleted derived tensors.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal
open scoped Pointwise

universe w w' u

namespace TauCeti.Prismatic.Nygaard.DiscreteFibre

variable {A B C L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing L]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {f : A →+* B} {q : A →+* C} {g : L →+* C} {Z : ModuleCat.{u} L}
  (sq : DiscreteFibre f q g Z) {I : Ideal A} {J : Ideal B} (hJ : J.FG) (hIJ : I.map f = J)
  (p : ℕ) (e : A) (hi : I ≤ span {(p : A)} ⊔ span {e}) (X : ModuleCat.{u} A)
  (hx : IsSMulRegular X (p : A)) (he : ∀ x : X, e • x = 0)
  (hflat : FlatOnFibre q g (.of A (QuotSMulTop (p : A) X)))

local notation "T" => derivedCompletedBaseChange J hJ f
local notation "L₀" => transport (derivedExtendScalars f)
local notation "QX" n => ModuleCat.of A (QuotSMulTop ((p : A) ^ n) X)
local notation "U" => derivedCompletionUnit J hJ

omit [HasDerivedCategory (ModuleCat A)] in
include hi he in
private theorem pow_le_annihilator_mod_pow (n : ℕ) :
    I ^ (n + 1) ≤ Module.annihilator A (QX n) := by
  refine pow_le_annihilator_of_pair hi (QX n) n
    (Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator _ _)) ?_
  intro x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul, he, map_zero]

include sq hIJ hi hx he hflat in
/-- The uncompleted derived extension of every finite reduction is already complete. -/
theorem isIso_unit_mod_pow (n : ℕ) :
    IsIso ((U).app ((L₀).obj (QX n))) := by
  have hge := isGE_transport_mod_pow (derivedExtendScalars f) hx (sq.isGE_extend _ hflat) n
  have hle : ((L₀).obj (QX n)).IsLE 0 := isLE_derivedExtendScalars f _ 0 inferInstance
  let c := isoSingleFunctorHomology ((L₀).obj (QX n)) 0 ≪≫
    (singleFunctor _ 0).mapIso (homologyZeroDerivedExtendScalarsSingleIso f (QX n))
  have ha : J ^ (n + 1) ≤ Module.annihilator B ((ModuleCat.extendScalars f).obj (QX n)) := by
    rw [← hIJ, ← Ideal.map_pow]
    exact map_le_annihilator_extendScalars f _ (pow_le_annihilator_mod_pow p e hi X he n)
  exact (isIso_derivedCompletionUnit_app_iff J hJ _).mpr ((derivedComplete J).prop_of_iso
    c.symm (derivedComplete_singleFunctor_of_pow_le_annihilator ha 0))

include sq hIJ hi he hflat in
/-- The transported residue module has no negative cohomology. -/
theorem isGE_transport_mod :
    ((transport T).obj (.of A (QuotSMulTop (p : A) X))).IsGE 0 := by
  have h := pow_le_annihilator_mod_pow p e hi X he 1
  rw [pow_one] at h
  exact t.isGE_of_iso (sq.transportIso hJ hIJ _ hflat h).symm 0

include sq hIJ hi hx he hflat in
/-- Multiplication by the prime stays injective on the completed tensor in degree zero. -/
theorem regular_transportH0 : IsSMulRegular ((transportH0 T).obj X) (p : B) :=
  regular_transportH0_of_mod T p X hx (sq.isGE_transport_mod hJ hIJ p e hi X he hflat)

variable {Y : ModuleCat.{u} B}
  (c : (transportH0 (derivedCompletedBaseChange J hJ f)).obj X ≅ Y)

/-- The derived tensor of a reduction by a power identifies with the reduction
of degree-zero cohomology of the completed tensor. -/
def extendModPowIso (n : ℕ) :
    (L₀).obj (QX n) ≅ (singleFunctor _ 0).obj (.of B (QuotSMulTop ((p : B) ^ n) Y)) := by
  have := sq.isIso_unit_mod_pow hJ hIJ p e hi X hx he hflat n
  exact asIso ((U).app ((L₀).obj (QX n))) ≪≫ transportModPowIso T p hx c
    (sq.isGE_transport_mod hJ hIJ p e hi X he hflat) n

local notation "E" => sq.extendModPowIso hJ hIJ p e hi X hx he hflat c

/-- Compatibility with every transition holds before completing the derived tensor. -/
theorem extendModPowIso_naturality {m n : ℕ} (h : m ≤ n) :
    (L₀).map (ModuleCat.ofHom (Submodule.factor
      (Submodule.smul_top_le_smul_top_of_dvd (M := X) (pow_dvd_pow (p : A) h)))) ≫ (E m).hom =
    (E n).hom ≫ (singleFunctor _ 0).map (ModuleCat.ofHom (Submodule.factor
      (Submodule.smul_top_le_smul_top_of_dvd (M := Y) (pow_dvd_pow (p : B) h)))) := by
  dsimp only [extendModPowIso, Iso.trans_hom, asIso_hom]
  rw [Category.assoc, ← transportModPowIso_naturality _ _ _ _ _ h, ← Category.assoc,
    ← Category.assoc]
  congr 1
  exact (U).naturality _

end TauCeti.Prismatic.Nygaard.DiscreteFibre
