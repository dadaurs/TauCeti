/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFlatGradesFibre
public import TauCeti.RingTheory.Prismatic.NygaardFlatGradesLimit
public import TauCeti.Algebra.Category.ModuleCat.Tower.Reduction
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient

-- Compute the terms and arrows of the tower of quotient modules.
import all TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

/-!
# Recovering a completed tensor from finite reductions

When the source fibre is relatively flat and the prime acts regularly, the
derived extensions of the finite reductions form a diagram of discrete objects.
Their degree-zero tower has vanishing `lim¹`. Its derived limit recovers the
completed tensor, with the expected projections to the finite reductions.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory Opposite Ideal
open scoped Pointwise

universe w w' v u

namespace TauCeti.Prismatic.Nygaard

open ModuleTower

variable {A : Type u} [CommRing A]

/-- The tower of quotients by positive powers of a scalar, starting at the first power. -/
abbrev modPowTower (a : A) (X : ModuleCat.{u} A) : ModuleTower.{u} A :=
  quotients (fun n ↦ a ^ (n + 1) • (⊤ : Submodule A X))
    (fun _ _ h ↦ Submodule.smul_top_le_smul_top_of_dvd (pow_dvd_pow a (Nat.succ_le_succ h)))

/-- Reduction modulo the power corresponding to a tower coordinate. -/
abbrev modPowTowerπ (a : A) (X : ModuleCat.{u} A) (n : ℕ) :
    X →ₗ[A] (modPowTower a X).obj (op n) :=
  quotientsπ _ _ n

private theorem bijective_toLimQuotients_of_eq (I : Ideal A) (X : ModuleCat.{u} A)
    [IsAdicComplete I X] (M : ℕ → Submodule A X) (hM : Antitone M)
    (he : M = fun n ↦ I ^ (n + 1) • (⊤ : Submodule A X)) :
    Function.Bijective (toLimQuotients M hM) := by
  subst M
  exact toLimReduction_bijective I X

/-- The canonical map into the limit of the power reductions of a complete module. -/
def modPowLimitEquiv (a : A) (X : ModuleCat.{u} A) [IsAdicComplete (span {a}) X] :
    X ≃ₗ[A] (modPowTower a X).lim :=
  LinearEquiv.ofBijective _ (bijective_toLimQuotients_of_eq (span {a}) X _ _ (by
    funext n
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]))

/-- Projection to each term is reduction modulo the corresponding power. -/
theorem modPowLimitEquiv_π (a : A) (X : ModuleCat.{u} A) [IsAdicComplete (span {a}) X]
    (n : ℕ) :
    (modPowTower a X).limπ n ∘ₗ (modPowLimitEquiv a X).toLinearMap =
      modPowTowerπ a X n :=
  limπ_comp_toLimQuotients _ _ n

/-- H⁰ of the derived scalar extensions of the finite reductions. -/
abbrev extendModPowTower {B : Type u} [CommRing B]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
    (f : A →+* B) (p : ℕ) (X : ModuleCat.{u} A) : ModuleTower.{u} B :=
  modPowTower (p : A) X ⋙ transportH0 (derivedExtendScalars f)

namespace DiscreteFibre

variable {B C L : Type u} [CommRing B] [CommRing C] [CommRing L]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {f : A →+* B} {q : A →+* C} {g : L →+* C} {Z : ModuleCat.{u} L}
  (sq : DiscreteFibre f q g Z) {I : Ideal A} {J : Ideal B} (hJ : J.FG) (hIJ : I.map f = J)
  (p : ℕ) (e : A) (hi : I ≤ span {(p : A)} ⊔ span {e}) (X : ModuleCat.{u} A)
  (hx : IsSMulRegular X (p : A)) (he : ∀ x : X, e • x = 0)
  (hflat : FlatOnFibre q g (.of A (QuotSMulTop (p : A) X))) {Y : ModuleCat.{u} B}
  (c : (transportH0 (derivedCompletedBaseChange J hJ f)).obj X ≅ Y)

local notation "T" => derivedCompletedBaseChange J hJ f
local notation "M" => modPowTower (p : A) X
local notation "N" => modPowTower (p : B) Y
local notation "D" => extendModPowTower f p X

/-- The finite tensors are simultaneously discrete, compatibly with all transitions. -/
def extendModPowTowerIso :
    M ⋙ transport (derivedExtendScalars f) ≅ N ⋙ singleFunctor _ 0 :=
  NatIso.ofComponents (fun k ↦ sq.extendModPowIso hJ hIJ p e hi X hx he hflat c (k.unop + 1))
    (fun a ↦ sq.extendModPowIso_naturality hJ hIJ p e hi X hx he hflat c
      (Nat.succ_le_succ (leOfHom a.unop)))

/-- The degree-zero modules of the derived tensors form the tower of reductions
of the completed tensor. -/
def extendModPowH0TowerIso : D ≅ N :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (sq.extendModPowTowerIso hJ hIJ p e hi X hx he hflat c) _ ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (singleFunctorCompHomologyFunctorIso _ 0) ≪≫
        Functor.rightUnitor _

local notation "E" => sq.extendModPowH0TowerIso hJ hIJ p e hi X hx he hflat c

include sq hIJ hi hx he hflat c in
/-- Vanishing of the first derived limit of the tower of finite tensors. -/
theorem subsingleton_limOne_extendModPow : Subsingleton (D).limOne := by
  have : Subsingleton (N).limOne :=
    (N).subsingleton_limOne_of_surjective (transition_quotients_surjective _ _)
  exact (limOneEquivOfIso E).toEquiv.subsingleton_congr.mpr this

variable (hp : (p : B) ∈ J)

include sq hIJ hi hx he hflat c hp in
/-- The module identified with H⁰ of the completed tensor is classically complete. -/
theorem isAdicComplete_transportH0 : IsAdicComplete (span {(p : B)}) Y := by
  have hc : IsDerivedComplete J ((transportH0 T).obj X) :=
    derivedComplete_iff_isDerivedComplete_homology.mp
      (derivedComplete_derivedCompletion_obj J hJ _) 0
  exact ((hc.of_linearEquiv c.toLinearEquiv).of_le
    ((span_singleton_le_iff_mem _).mpr hp)).isAdicComplete_span_singleton_of_isSMulRegular
      ((c.toLinearEquiv.isSMulRegular_congr _).mp
        (sq.regular_transportH0 hJ hIJ p e hi X hx he hflat))

/-- Reconstruct H⁰ of the completed tensor from the uncompleted finite tensors. -/
def extendModPowLimitEquiv : Y ≃ₗ[B] (D).lim :=
  have := sq.isAdicComplete_transportH0 hJ hIJ p e hi X hx he hflat c hp
  (modPowLimitEquiv (p : B) Y).trans (limEquivOfIso E).symm

local notation "L₀" => sq.extendModPowLimitEquiv hJ hIJ p e hi X hx he hflat c hp

/-- At every finite stage the limit comparison is given by reduction. -/
theorem extendModPowLimitEquiv_π (n : ℕ) :
    ((E).hom.app (op n)).hom ∘ₗ (D).limπ n ∘ₗ (L₀).toLinearMap =
      modPowTowerπ (p : B) Y n := by
  have := sq.isAdicComplete_transportH0 hJ hIJ p e hi X hx he hflat c hp
  rw [← LinearMap.comp_assoc, ← limπ_comp_limMap, LinearMap.comp_assoc]
  refine Eq.trans ?_ (modPowLimitEquiv_π (p : B) Y n)
  ext y
  apply congrArg ((N).limπ n)
  rw [LinearMap.comp_apply, ← limEquivOfIso_apply]
  exact (limEquivOfIso E).apply_symm_apply (modPowLimitEquiv (p : B) Y y)

variable [HasDerivedCategory.{v} (ModuleTower.{u} B)]

local notation "S" => singleFunctor (ModuleCat B) 0

/-- The derived limit of the discrete finite tensors recovers the target module. -/
def derivedLimitExtendModPowIso :
    (S).obj Y ≅ (derivedLimit B).obj ((singleFunctor _ 0).obj D) :=
  (S).mapIso (L₀).toModuleIso ≪≫ ((D).derivedLimitSingleIso
    (sq.subsingleton_limOne_extendModPow hJ hIJ p e hi X hx he hflat c)).symm

/-- The derived comparison induces the expected reductions on the nose. -/
theorem derivedLimitExtendModPowIso_π (n : ℕ) :
    ((sq.derivedLimitExtendModPowIso hJ hIJ p e hi X hx he hflat c hp).hom ≫
      (derivedLimitπNatTrans B n).app ((singleFunctor _ 0).obj D) ≫
      (((evaluation ℕᵒᵖ (ModuleCat.{u} B)).obj (op n)).mapDerivedCategorySingleFunctor 0).hom.app D)
        ≫ (S).map ((E).hom.app (op n)) = (S).map (ModuleCat.ofHom (modPowTowerπ (p : B) Y n)) := by
  rw [derivedLimitExtendModPowIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc _ _ (_ ≫ _), derivedLimitSingleIso_inv_π, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (S).map (ModuleCat.hom_ext
    (sq.extendModPowLimitEquiv_π hJ hIJ p e hi X hx he hflat c hp n))

/-- The derived completed extension itself is the derived limit of the discrete
finite extensions. No choice of presentation of the target module is required. -/
def completedExtensionIsoDerivedLimit :
    (transport T).obj X ≅ (derivedLimit B).obj ((singleFunctor _ 0).obj D) :=
  have := sq.isGE_transport hJ hIJ p hp e hi X hx he hflat
  have := isLE_transport T X
  isoSingleFunctorHomology _ 0 ≪≫
    sq.derivedLimitExtendModPowIso hJ hIJ p e hi X hx he hflat (Iso.refl _) hp

end DiscreteFibre

end TauCeti.Prismatic.Nygaard
