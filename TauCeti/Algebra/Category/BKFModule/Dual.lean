/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
public import TauCeti.CategoryTheory.Inserter.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory

/-!
# Duals of finite projective Breuil–Kisin–Fargues modules

Let `M` be a Breuil–Kisin–Fargues module whose underlying `A`-module is projective, for instance
free. The linear forms `M^∨ = Hom_A(M, A)`, with the mate of `φ_M⁻¹` as linearized Frobenius, are
again a projective Breuil–Kisin–Fargues module (`TauCeti.BKFModule.dual`), and it is a right dual of
`M` for the tensor product, with evaluation `f ⊗ m ↦ f m`
(`TauCeti.BKFModule.exactPairingDual`). So the linearized Frobenius of
`M^∨` is characterised by `⟨F f, F m⟩ = 1 ⊗ φ(f m)` in `L ⊗_A A`
(`TauCeti.BKFModule.map_evaluation_dual_frobenius`). No inverse of `φ` is used.

The finite free Breuil–Kisin–Fargues modules form a symmetric monoidal subcategory, and it is rigid
(`TauCeti.BKFModule.freeRigidCategory`).

## Main definitions

* `TauCeti.BKFModule.dual M`: the dual of a projective Breuil–Kisin–Fargues module.
* `TauCeti.BKFModule.exactPairingDual M`: the exact pairing of `M` with its dual.
* `TauCeti.BKFModule.freeRigidCategory`: finite free Breuil–Kisin–Fargues modules form a rigid
  category.

## Main results

* `TauCeti.BKFModule.evaluation_dual_tmul`: the evaluation is `f ⊗ m ↦ f m`.
* `TauCeti.BKFModule.map_evaluation_dual_frobenius`: the pairing of the Frobenii of `M^∨` and `M`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.BKFModule

variable {A : Type u} [CommRing A] {φ : A →+* A} {L : Type u} [CommRing L] [Algebra A L] {ϖ : A}

/-- Finite free Breuil–Kisin–Fargues modules are closed under tensor products and contain the
unit. -/
instance : (isFree φ L ϖ).IsMonoidal where
  prop_unit := inferInstanceAs (Module.Free A A)
  prop_tensor M N hM hN :=
    haveI : Module.Free A M.carrier := hM
    haveI : Module.Free A N.carrier := hN
    inferInstanceAs (Module.Free A (M.carrier ⊗[A] N.carrier))

variable (M : BKFModule φ L ϖ) [Module.Projective A M.carrier]

/-- If `M` is finitely presented and `S⁻¹M` is free over `S⁻¹A`, then so is `S⁻¹(M^∨)`, which is the
dual of `S⁻¹M`. -/
private theorem free_localizedModule_dual {A M : Type*} [CommRing A] (S : Submonoid A)
    [AddCommGroup M] [Module A M] [Module.FinitePresentation A M]
    [Module.Free (Localization S) (LocalizedModule S M)] :
    Module.Free (Localization S) (LocalizedModule S (Module.Dual A M)) :=
  haveI : Module.Free (Localization S)
      (LocalizedModule S M →ₗ[Localization S] LocalizedModule S A) :=
    .of_equiv ((IsLocalizedModule.linearEquiv S (Algebra.linearMap A (Localization S))
      (LocalizedModule.mkLinearMap S A)).extendScalarsOfIsLocalization S
        (Localization S)).congrRight
  .of_equiv ((IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S (Module.Dual A M))
    (LocalizedModule.map S (M := M) (N := A))).extendScalarsOfIsLocalization S
      (Localization S)).symm

/-- The linear forms on a projective Breuil–Kisin–Fargues module satisfy the finiteness conditions
of a Breuil–Kisin–Fargues module, and their linearized Frobenius is invertible. -/
theorem isBKFModule_rightDual : IsBKFModule φ L ϖ
    (Inserter.rightDual M.obj (ModuleCat.of A (Module.Dual A M.carrier))) :=
  ⟨Module.finitePresentation_of_projective A (Module.Dual A M.carrier),
    free_localizedModule_dual (M := M.carrier) (.powers ϖ), inferInstance⟩

/-- The **dual** of a projective Breuil–Kisin–Fargues module `M`: the linear forms on `M`, with the
mate of the inverse of `φ_M` as linearized Frobenius. -/
@[expose] def dual : BKFModule φ L ϖ :=
  ⟨Inserter.rightDual M.obj (ModuleCat.of A (Module.Dual A M.carrier)), isBKFModule_rightDual M⟩

@[simp] theorem dual_carrier : (dual M).carrier = ModuleCat.of A (Module.Dual A M.carrier) := (rfl)

/-- The dual of a finite free Breuil–Kisin–Fargues module is finite free. -/
theorem isFree_dual (M : BKFModule φ L ϖ) [Module.Free A M.carrier] : isFree φ L ϖ (dual M) :=
  inferInstanceAs (Module.Free A (Module.Dual A M.carrier))

/-- A projective Breuil–Kisin–Fargues module and its dual form an exact pairing, on the exact
pairing of the underlying modules. -/
instance exactPairingDual : ExactPairing M (dual M) :=
  letI : ExactPairing M.obj (dual M).obj :=
    Inserter.exactPairing M.obj (ModuleCat.of A (Module.Dual A M.carrier))
  ObjectProperty.exactPairingFullSubcategory M (dual M)

theorem evaluation_dual_hom_hom : (ε_ M (dual M)).hom.hom =
    ε_ M.carrier (ModuleCat.of A (Module.Dual A M.carrier)) :=
  letI : ExactPairing M.obj (dual M).obj :=
    Inserter.exactPairing M.obj (ModuleCat.of A (Module.Dual A M.carrier))
  congrArg Inserter.Hom.hom (ObjectProperty.exactPairingFullSubcategory_evaluation_hom M (dual M))

theorem coevaluation_dual_hom_hom : (η_ M (dual M)).hom.hom =
    η_ M.carrier (ModuleCat.of A (Module.Dual A M.carrier)) :=
  letI : ExactPairing M.obj (dual M).obj :=
    Inserter.exactPairing M.obj (ModuleCat.of A (Module.Dual A M.carrier))
  congrArg Inserter.Hom.hom (ObjectProperty.exactPairingFullSubcategory_coevaluation_hom M (dual M))

/-- The evaluation of the dual is `f ⊗ m ↦ f m`. -/
theorem evaluation_dual_tmul (f : Module.Dual A M.carrier) (m : M.carrier) :
    (ε_ M (dual M)).hom.hom (TensorProduct.tmul A (M := Module.Dual A M.carrier) (N := M.carrier)
      f m) = f m :=
  (ConcreteCategory.congr_hom (evaluation_dual_hom_hom M) _).trans
    (ModuleCat.evaluation_dual_tmul M.carrier f m)

/-- The Frobenii of `M^∨` and of `M` pair to `⟨F f, F m⟩ = 1 ⊗ φ(f m)` in `L ⊗_A A`. -/
theorem map_evaluation_dual_frobenius (f : Module.Dual A M.carrier) (m : M.carrier) :
    (ModuleCat.extendScalars (algebraMap A L)).map (ε_ M (dual M)).hom.hom
        (Functor.LaxMonoidal.μ (ModuleCat.extendScalars (algebraMap A L)) (dual M).carrier M.carrier
          (TensorProduct.tmul L
            (M := (ModuleCat.extendScalars (algebraMap A L)).obj (dual M).carrier)
            (N := (ModuleCat.extendScalars (algebraMap A L)).obj M.carrier)
            ((dual M).frobenius f) (M.frobenius m))) =
      ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (φ (f m)) :=
  (congrArg _ (tensorObj_frobenius_tmul (dual M) M f m)).symm.trans <|
    (map_frobenius (ε_ M (dual M)) _).trans <|
      (congrArg _ (evaluation_dual_tmul M f m)).trans (tensorUnit_frobenius_apply (f m))

/-- **Finite free Breuil–Kisin–Fargues modules form a rigid category**: the dual is a right dual,
and by the symmetry also a left dual. -/
instance freeRigidCategory : RigidCategory (isFree φ L ϖ).FullSubcategory where
  rightDual M :=
    haveI : Module.Free A M.obj.carrier := M.property
    { rightDual := ⟨dual M.obj, isFree_dual M.obj⟩
      exact := ObjectProperty.exactPairingFullSubcategory M ⟨dual M.obj, isFree_dual M.obj⟩ }
  leftDual M :=
    haveI : Module.Free A M.obj.carrier := M.property
    letI : HasRightDual M :=
      { rightDual := ⟨dual M.obj, isFree_dual M.obj⟩
        exact := ObjectProperty.exactPairingFullSubcategory M ⟨dual M.obj, isFree_dual M.obj⟩ }
    BraidedCategory.hasLeftDualOfHasRightDual

end TauCeti.BKFModule
