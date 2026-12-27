/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTorChange
public import TauCeti.RingTheory.Prismatic.NygaardTorsionExtension
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Tor

/-!
# Completed transport from relative flatness of a special fibre

Suppose `B` over `A` has discrete derived reduction along `A → C`,
and this reduction is induced from a module over a coefficient ring
`S → C`, also without higher Tor. We test a module killed by two
parameters by asking for flatness of its restriction to `S`. This
uses no flatness of `A → B` or of the coefficient change.
-/

public noncomputable section

open CategoryTheory Limits DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B C S : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing S]
  (f : A →+* B) (q : A →+* C) (g : S →+* C) (Z : ModuleCat.{u} S)

/-- The two ordinary tensors agree over `C` and both compute their
respective derived tensors. -/
structure DiscreteFibre : Prop where
  left : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} A) n).obj
    ((ModuleCat.restrictScalars f).obj (.of B B))).obj
      ((ModuleCat.restrictScalars q).obj (.of C C)))
  right : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} S) n).obj Z).obj
    ((ModuleCat.restrictScalars g).obj (.of C C)))
  comparison : Nonempty ((ModuleCat.extendScalars q).obj
    ((ModuleCat.restrictScalars f).obj (.of B B)) ≅ (ModuleCat.extendScalars g).obj Z)

/-- The given module comes from a `C`-module flat over `S`. -/
def FlatOnFibre (X : ModuleCat.{u} A) : Prop :=
  ∃ Y : ModuleCat.{u} C, Nonempty (X ≅ (ModuleCat.restrictScalars q).obj Y) ∧
    Module.Flat S ((ModuleCat.restrictScalars g).obj Y)

namespace DiscreteFibre

variable {f q g Z} (sq : DiscreteFibre f q g Z)

include sq in
theorem tor (X : ModuleCat.{u} A) (hx : FlatOnFibre q g X) (n : ℕ) (hn : 0 < n) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj X).obj
      ((ModuleCat.restrictScalars f).obj (.of B B))) := by
  obtain ⟨Y, ⟨e⟩, hY⟩ := hx
  obtain ⟨a⟩ := sq.comparison
  exact (isZero_tor_of_flat_restriction q _ Y sq.left g Z sq.right a n hn).of_iso
    (((Tor (ModuleCat.{u} A) n).mapIso e).app _)

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {I : Ideal A} {J : Ideal B} (hJ : J.FG) (hIJ : I.map f = J)

local notation "T" => derivedCompletedBaseChange J hJ f

include sq in
theorem isGE_extend (X : ModuleCat.{u} A) (hx : FlatOnFibre q g X) :
    ((transport (derivedExtendScalars f)).obj X).IsGE 0 := by
  refine (isGE_iff _ _).mpr fun i hi ↦ ?_
  let n := (-i).toNat
  have hn : 0 < n := by omega
  rw [show i = -(n : ℤ) by omega]
  exact (isZero_homology_derivedExtendScalars_single_iff f X n).mpr (sq.tor X hx n hn)

/-- On fibre-flat modules killed by a power, completion after extension
computes the ordinary extension. -/
def transportIso (X : ModuleCat.{u} A) (hflat : FlatOnFibre q g X)
    {m : ℕ} (hx : I ^ m ≤ Module.annihilator A X) :
    (transport T).obj X ≅ (singleFunctor _ 0).obj ((ModuleCat.extendScalars f).obj X) := by
  let Y := (transport (derivedExtendScalars f)).obj X
  have : Y.IsGE 0 := sq.isGE_extend X hflat
  have : Y.IsLE 0 := isLE_derivedExtendScalars f _ 0 inferInstance
  let e := isoSingleFunctorHomology Y 0 ≪≫
    (singleFunctor _ 0).mapIso (homologyZeroDerivedExtendScalarsSingleIso f X)
  have h : J ^ m ≤ Module.annihilator B ((ModuleCat.extendScalars f).obj X) := by
    rw [← hIJ, ← Ideal.map_pow]
    exact map_le_annihilator_extendScalars f X hx
  have := (isIso_derivedCompletionUnit_app_iff J hJ Y).mpr
    ((derivedComplete J).prop_of_iso e.symm
      (derivedComplete_singleFunctor_of_pow_le_annihilator h 0))
  exact (asIso ((derivedCompletionUnit J hJ).app Y)).symm ≪≫ e

include sq hIJ in
/-- Lift discreteness of transport from the fibre of a torsion-free module. -/
theorem isGE_transport (p : ℕ) (hp : (p : B) ∈ J) (e : A)
    (hi : I ≤ span {(p : A)} ⊔ span {e}) (X : ModuleCat.{u} A)
    (hx : IsSMulRegular X (p : A)) (he : ∀ x : X, e • x = 0)
    (hflat : FlatOnFibre q g (.of A (QuotSMulTop (p : A) X))) :
    ((transport T).obj X).IsGE 0 := by
  refine isGE_transport_of_mod hJ f p hp X hx ?_
  let Y := ModuleCat.of A (QuotSMulTop (p : A) X)
  have h : I ^ (1 + 1) ≤ Module.annihilator A Y := by
    apply pow_le_annihilator_of_pair hi Y 1
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [pow_one, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Submodule.mem_top, rfl⟩
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, he, map_zero]
  exact t.isGE_of_iso (sq.transportIso hJ hIJ Y hflat h).symm 0

end DiscreteFibre

end TauCeti.Prismatic.Nygaard
