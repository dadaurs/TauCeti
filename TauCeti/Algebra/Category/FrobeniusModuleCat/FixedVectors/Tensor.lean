/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Constant

/-!
# Tensor products of constant Frobenius modules

Scalar extension from the constants commutes with tensor products. On pure tensors
the comparison sends `1 ⊗ (m ⊗ n)` to `(1 ⊗ m) ⊗ (1 ⊗ n)`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory ModuleCat
open scoped TensorProduct

universe v u

namespace TauCeti.FrobeniusModuleCat

variable {A : Type v} [CommRing A] {S : Type u} [CommRing S] {σ : S →+* S}
  (c : A →+* S) (hc : ∀ a, σ (c a) = c a) (M N : ModuleCat.{u} A)

private def tensorComparison :
    (ModuleCat.extendScalars c).obj (ModuleCat.of A (M ⊗[A] N)) ≅
      (ModuleCat.extendScalars c).obj M ⊗ (ModuleCat.extendScalars c).obj N :=
  let := c.toAlgebra
  (TensorProduct.AlgebraTensorModule.distribBaseChange A S M N).toModuleIso

private theorem tensorComparison_oneTmul (m : M) (n : N) :
    (tensorComparison c M N).hom (ExtendScalars.oneTmul c _ (m ⊗ₜ[A] n)) =
      (ExtendScalars.oneTmul c M m) ⊗ₜ[S] (ExtendScalars.oneTmul c N n) := by
  let := c.toAlgebra
  erw [ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply]
  rfl

/-- The tensor comparison of constant modules is Frobenius-equivariant. -/
def constantTensorIso :
    (constant c hc).obj (ModuleCat.of A (M ⊗[A] N)) ≅
      (constant c hc).obj M ⊗ (constant c hc).obj N := by
  let X := (constant c hc).obj (ModuleCat.of A (M ⊗[A] N))
  let Y := (constant c hc).obj M ⊗ (constant c hc).obj N
  let e := tensorComparison c M N
  refine isoMkOfFrobenius e ?_
  have h : e.hom.hom ∘ₛₗ X.frobenius = Y.frobenius ∘ₛₗ e.hom.hom := by
    refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul c _) fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      refine (congrArg e.hom.hom (constant_frobenius_oneTmul c hc _ _)).trans ?_
      have he := tensorComparison_oneTmul c M N m n
      refine he.trans (Eq.trans ?_ (congrArg Y.frobenius he.symm))
      symm
      refine (tensor_frobenius_tmul ((constant c hc).obj M) ((constant c hc).obj N) _ _).trans ?_
      rw [constant_frobenius_oneTmul, constant_frobenius_oneTmul]
      rfl
    | add a b ha hb =>
      erw [map_add, map_add, map_add, ha, hb]
  exact LinearMap.congr_fun h

theorem constantTensorIso_hom_oneTmul (m : M) (n : N) :
    (constantTensorIso c hc M N).hom.hom.f (ExtendScalars.oneTmul c _ (m ⊗ₜ[A] n)) =
      (ExtendScalars.oneTmul c M m) ⊗ₜ[S] (ExtendScalars.oneTmul c N n) := by
  unfold constantTensorIso
  erw [isoMkOfFrobenius_hom_hom_f]
  exact tensorComparison_oneTmul c M N m n

variable (X Y : FrobeniusModuleCat σ)

/-- Tensoring a pair of fixed vectors gives a fixed vector of the tensor product. -/
def fixedVectorsTensor :
    ModuleCat.of A ((fixedVectors c hc).obj X ⊗[A] (fixedVectors c hc).obj Y) ⟶
      (fixedVectors c hc).obj (X ⊗ Y) :=
  (constantUnit c hc).app _ ≫
    (fixedVectors c hc).map (constantTensorIso c hc _ _).hom ≫
    (fixedVectors c hc).map ((constantCounit c hc).app X ⊗ₘ (constantCounit c hc).app Y)

theorem fixedVectorsι_fixedVectorsTensor (x : (fixedVectors c hc).obj X)
    (y : (fixedVectors c hc).obj Y) :
    (X ⊗ Y).fixedVectorsι c hc (fixedVectorsTensor c hc X Y (x ⊗ₜ[A] y)) =
      X.fixedVectorsι c hc x ⊗ₜ[S] Y.fixedVectorsι c hc y := by
  refine (fixedVectorsι_map c hc
    ((constantCounit c hc).app X ⊗ₘ (constantCounit c hc).app Y)
    ((fixedVectors c hc).map (constantTensorIso c hc _ _).hom
      ((constantUnit c hc).app _ (x ⊗ₜ[A] y)))).trans ?_
  erw [fixedVectorsι_map, fixedVectorsι_constantUnit, constantTensorIso_hom_oneTmul, tensorHom_hom_f,
    constantCounit_app_hom_f, constantCounit_app_hom_f, ModuleCat.MonoidalCategory.tensorHom_tmul,
    fixedVectorsComparison_oneTmul, fixedVectorsComparison_oneTmul]

/-- When the evaluation maps for both factors and the unit at the tensor of
invariants are invertible, the canonical tensor comparison is an isomorphism. -/
theorem isIso_fixedVectorsTensor [IsIso ((constantCounit c hc).app X)]
    [IsIso ((constantCounit c hc).app Y)]
    [IsIso ((constantUnit c hc).app
      (ModuleCat.of A ((fixedVectors c hc).obj X ⊗[A] (fixedVectors c hc).obj Y)))] :
    IsIso (fixedVectorsTensor c hc X Y) := by
  unfold fixedVectorsTensor
  infer_instance

end TauCeti.FrobeniusModuleCat
