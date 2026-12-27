/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletelyFlat
public import TauCeti.RingTheory.Prismatic.NygaardTorsionExtension
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Tor
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Algebra.Homology.BalancedTor.Commutative

/-!
# Discreteness under completely flat base change

The finite level Tor criterion computes the derived tensor product on
modules killed by an ideal power. Completion acts trivially there.
Derived Nakayama and bounded torsion then give a lower bound for
modules annihilated by a second parameter.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal TauCeti.DerivedDeRham

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {I : Ideal A} {J : Ideal B} (hJ : J.FG) (f : A →+* B)
  (hf : IsCompletelyFlatModule A I ((ModuleCat.restrictScalars f).obj (.of B B)))
  (he : I.map f = J)

local notation "T" => derivedCompletedBaseChange J hJ f

include hf in
/-- Derived extension of scalars is discrete on primary torsion. -/
theorem isGE_extend_of_primary (X : ModuleCat.{u} A) (hx : I.primaryComponent X = ⊤) :
    ((transport (derivedExtendScalars f)).obj X).IsGE 0 := by
  refine (isGE_iff _ _).mpr fun i hi ↦ ?_
  let n := (-i).toNat
  have hn : 0 < n := by omega
  have hi' : i = -(n : ℤ) := by omega
  rw [hi']
  exact (isZero_homology_derivedExtendScalars_single_iff f X n).mpr
    ((hf.isZero_Tor_of_primaryComponent_eq_top hx hn).of_iso (((torSwapIso A n).app X).app _))

include hf he in
/-- The completed tensor of a module killed by a power is its ordinary extension. -/
def transportTorsionIso (X : ModuleCat.{u} A) {m : ℕ} (hx : I ^ m ≤ Module.annihilator A X) :
    (transport T).obj X ≅ (singleFunctor _ 0).obj ((ModuleCat.extendScalars f).obj X) := by
  let Y := (transport (derivedExtendScalars f)).obj X
  have : Y.IsGE 0 := isGE_extend_of_primary f hf X
    (I.primaryComponent_eq_top_of_le_annihilator hx)
  have : Y.IsLE 0 := isLE_derivedExtendScalars f _ 0 inferInstance
  let e := isoSingleFunctorHomology Y 0 ≪≫
    (singleFunctor _ 0).mapIso (homologyZeroDerivedExtendScalarsSingleIso f X)
  have h : J ^ m ≤ Module.annihilator B ((ModuleCat.extendScalars f).obj X) := by
    rw [← he, ← Ideal.map_pow]
    exact map_le_annihilator_extendScalars f X hx
  have := (isIso_derivedCompletionUnit_app_iff J hJ Y).mpr
    ((derivedComplete J).prop_of_iso e.symm
      (derivedComplete_singleFunctor_of_pow_le_annihilator h 0))
  exact (asIso ((derivedCompletionUnit J hJ).app Y)).symm ≪≫ e

include hf he in
/-- Lower bound on a bounded module killed by one of two parameters. -/
theorem isGE_transport_of_completelyFlat (p : ℕ) (hp : (p : B) ∈ J)
    (e : A) (hi : I ≤ span {(p : A)} ⊔ span {e})
    (X : ModuleCat.{u} A) (hx : ∀ x : X, e • x = 0)
    (k : ℕ) (hk : ∀ x : X, (p : A) ^ (k + 1) • x = 0 → (p : A) ^ k • x = 0) :
    ((transport T).obj X).IsGE 0 := by
  refine isGE_transport_of_bounded hJ f p hp e ?_ X hx k hk
  intro N m hm hn
  exact t.isGE_of_iso (transportTorsionIso hJ f hf he N
    (pow_le_annihilator_of_pair hi N m hm hn)).symm 0

end TauCeti.Prismatic.Nygaard
