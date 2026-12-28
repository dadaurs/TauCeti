/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.RankOne
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.CategoryTheory.Inserter.Monoidal
public import TauCeti.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Tensor products of Breuil–Kisin–Fargues modules

The tensor product `M ⊗_A N` of two Breuil–Kisin–Fargues modules, with the linearized Frobenius
`φ_M ⊗ φ_N`, is a Breuil–Kisin–Fargues module: it is finitely presented, and
`(M ⊗ N)[1/ϖ] = M[1/ϖ] ⊗ N[1/ϖ]` is free. So Breuil–Kisin–Fargues modules are a symmetric monoidal
full subcategory of the inserter of `L ⊗_{A,φ} -` and `L ⊗_A -`, whose monoidal structure is that of
`TauCeti.CategoryTheory.Inserter.Monoidal`. The Frobenius of `M ⊗ N` is `m ⊗ n ↦ F m ⊗ F n`
(`TauCeti.BKFModule.tensorObj_frobenius_tmul`), and the unit is `(A, φ)`
(`TauCeti.BKFModule.tensorUnitIso`).

The tensor product of the rank-one modules of `u` and `v` is that of `u v`
(`TauCeti.BKFModule.rankOneTensorIso`). In particular `A{m} ⊗ A{n} ≅ A{m + n}`
(`TauCeti.BKFModule.twistTensorIso`), so the twists are invertible objects.

## Main definitions

* The `ObjectProperty.IsMonoidal` instance on `TauCeti.IsBKFModule φ L ϖ`. With it, Mathlib's
  instances for full subcategories make `TauCeti.BKFModule φ L ϖ` a symmetric monoidal category.
* `TauCeti.BKFModule.tensorUnitIso`: the unit of the tensor product is
  `TauCeti.BKFModule.unit φ L ϖ`.
* `TauCeti.BKFModule.rankOneTensorIso`, `TauCeti.BKFModule.twistTensorIso` and
  `TauCeti.BKFModule.twistTensorNegIso`: tensor products of rank-one modules and of twists.

## Main results

* `TauCeti.BKFModule.tensorObj_linearization_hom` and
  `TauCeti.BKFModule.tensorObj_frobenius_tmul`: the Frobenius of a tensor product.
* `TauCeti.BKFModule.map_tensorObj_frobenius_of_tmul`: compatibility with the Frobenii can be
  checked on pure tensors.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22 and Example 4.24.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti

variable {A : Type u} [CommRing A] {φ : A →+* A} {L : Type u} [CommRing L] [Algebra A L] {ϖ : A}

/-- If `M[1/ϖ]` and `N[1/ϖ]` are free over `A[1/ϖ]`, so is `(M ⊗ N)[1/ϖ]`. -/
private theorem free_localizedModule_tensorProduct {A M N : Type*} [CommRing A] (S : Submonoid A)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Free (Localization S) (LocalizedModule S M)]
    [Module.Free (Localization S) (LocalizedModule S N)] :
    Module.Free (Localization S) (LocalizedModule S (M ⊗[A] N)) :=
  haveI := Module.Free.of_equiv (LocalizedModule.equivTensorProduct S M)
  haveI := Module.Free.of_equiv (LocalizedModule.equivTensorProduct S N)
  .of_equiv ((LocalizedModule.equivTensorProduct S (M ⊗[A] N)).trans
    (TensorProduct.AlgebraTensorModule.distribBaseChange A (Localization S) M N)).symm

/-- Breuil–Kisin–Fargues modules are closed under tensor products and contain the unit. -/
instance : (IsBKFModule φ L ϖ).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.FinitePresentation A A),
    .of_equiv (LocalizedModule.equivTensorProduct (.powers ϖ) A ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid A (Localization.Away ϖ) (Localization.Away ϖ)).symm, by
    rw [Inserter.tensorUnit_hom]; infer_instance⟩
  prop_tensor M N hM hN := by
    have := hM.1
    have := hN.1
    have := hM.2.1
    have := hN.2.1
    have := hM.2.2
    have := hN.2.2
    refine ⟨inferInstanceAs (Module.FinitePresentation A (M.obj ⊗[A] N.obj)),
      free_localizedModule_tensorProduct (M := M.obj) (N := N.obj) (.powers ϖ), ?_⟩
    rw [Inserter.tensorObj_hom]
    infer_instance

namespace BKFModule

variable (M N : BKFModule φ L ϖ)

@[simp] theorem tensorObj_carrier : (M ⊗ N).carrier = M.carrier ⊗ N.carrier := (rfl)

@[simp] theorem tensorUnit_carrier : (𝟙_ (BKFModule φ L ϖ)).carrier = 𝟙_ (ModuleCat A) := (rfl)

instance free_tensorObj [Module.Free A M.carrier] [Module.Free A N.carrier] :
    Module.Free A (M ⊗ N).carrier :=
  inferInstanceAs (Module.Free A (M.carrier ⊗[A] N.carrier))

instance free_tensorUnit : Module.Free A (𝟙_ (BKFModule φ L ϖ)).carrier :=
  inferInstanceAs (Module.Free A A)

/-- Finite free BKF modules form a symmetric monoidal full subcategory. -/
instance isFree_isMonoidal : (isFree φ L ϖ).IsMonoidal where
  prop_unit := free_tensorUnit
  prop_tensor M N hM hN := by
    have : Module.Free A M.carrier := hM
    have : Module.Free A N.carrier := hN
    exact free_tensorObj M N

/-- The linearized Frobenius of a tensor product is the tensor product of the linearized
Frobenii. -/
theorem tensorObj_linearization_hom : (M ⊗ N).linearization.hom =
    Functor.OplaxMonoidal.δ (ModuleCat.extendScalars ((algebraMap A L).comp φ))
        M.carrier N.carrier ≫
      (M.linearization.hom ⊗ₘ N.linearization.hom) ≫
        Functor.LaxMonoidal.μ (ModuleCat.extendScalars (algebraMap A L)) M.carrier N.carrier := by
  rw [linearization_hom, linearization_hom, linearization_hom]
  exact Inserter.tensorObj_hom M.obj N.obj

/-- The linearized Frobenius of the unit object is `L ⊗_{A,φ} A ≅ L ≅ L ⊗_A A`. -/
theorem tensorUnit_linearization_hom : (𝟙_ (BKFModule φ L ϖ)).linearization.hom =
    Functor.OplaxMonoidal.η (ModuleCat.extendScalars ((algebraMap A L).comp φ)) ≫
      Functor.LaxMonoidal.ε (ModuleCat.extendScalars (algebraMap A L)) := by
  rw [linearization_hom]
  exact Inserter.tensorUnit_hom

/-- The Frobenius of a tensor product: `F (m ⊗ n) = F m ⊗ F n`, through the identification of
`(L ⊗ M) ⊗_L (L ⊗ N)` with `L ⊗ (M ⊗ N)`. -/
theorem tensorObj_frobenius_tmul (m : M.carrier) (n : N.carrier) :
    (M ⊗ N).frobenius (TensorProduct.tmul A (M := M.carrier) (N := N.carrier) m n) =
      Functor.LaxMonoidal.μ (ModuleCat.extendScalars (algebraMap A L)) M.carrier N.carrier
        (TensorProduct.tmul L (M := (ModuleCat.extendScalars (algebraMap A L)).obj M.carrier)
          (N := (ModuleCat.extendScalars (algebraMap A L)).obj N.carrier)
          (M.frobenius m) (N.frobenius n)) := by
  rw [frobenius_apply, frobenius_apply, frobenius_apply, tensorObj_linearization_hom]
  rfl

/-- The Frobenius of the unit object is `a ↦ 1 ⊗ φ(a)`. -/
theorem tensorUnit_frobenius_apply (a : A) :
    (𝟙_ (BKFModule φ L ϖ)).frobenius a =
      ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A) (φ a) := by
  rw [frobenius_apply, tensorUnit_linearization_hom]
  have h : Functor.OplaxMonoidal.η (ModuleCat.extendScalars ((algebraMap A L).comp φ))
      ((1 : L) ⊗ₜ[A,(algebraMap A L).comp φ] a) = algebraMap A L (φ a) :=
    letI := ((algebraMap A L).comp φ).toAlgebra
    (ConcreteCategory.congr_hom (ModuleCat.extendScalars_η _) _).trans
      ((TensorProduct.AlgebraTensorModule.rid_tmul (R := A) (A := L) a (1 : L)).trans (mul_one _))
  refine (ModuleCat.comp_apply _ _ _).trans ((congrArg _ h).trans ?_)
  refine (ModuleCat.extendScalars_ε_apply _ _).trans ?_
  have h' := map_smulₛₗ (ModuleCat.ExtendScalars.oneTmul (algebraMap A L) (ModuleCat.of A A))
    (φ a) (1 : A)
  rw [smul_eq_mul, mul_one] at h'
  rw [h', ModuleCat.ExtendScalars.oneTmul_apply]
  exact (congrArg (· ⊗ₜ[A,algebraMap A L] (1 : A)) (mul_one _).symm).trans
    (ModuleCat.ExtendScalars.smul_tmul (algebraMap A L) (M := ModuleCat.of A A) _ _ _).symm

/-- The unit object of the tensor product is the module `(A, φ)`. -/
def tensorUnitIso : 𝟙_ (BKFModule φ L ϖ) ≅ unit φ L ϖ :=
  isoMk (Iso.refl (ModuleCat.of A A)) <| (map_comp_linearization_hom_iff _).mpr fun a ↦
    (ConcreteCategory.congr_hom ((ModuleCat.extendScalars (algebraMap A L)).map_id
      (ModuleCat.of A A)) _).trans
        ((tensorUnit_frobenius_apply a).trans (unit_frobenius_apply ϖ a).symm)

@[simp]
theorem tensorUnitIso_inv_hom_hom :
    (tensorUnitIso (φ := φ) (L := L) (ϖ := ϖ)).inv.hom.hom = 𝟙 (ModuleCat.of A A) := by
  unfold tensorUnitIso
  exact isoMk_inv_hom_hom _ _

variable {M N} in
/-- A module map out of a tensor product commutes with the Frobenii as soon as it does so on pure
tensors. -/
theorem map_tensorObj_frobenius_of_tmul {P : BKFModule φ L ϖ}
    (f : M.carrier ⊗ N.carrier ⟶ P.carrier)
    (hf : ∀ m n, (ModuleCat.extendScalars (algebraMap A L)).map f
        (Functor.LaxMonoidal.μ (ModuleCat.extendScalars (algebraMap A L)) M.carrier N.carrier
          (TensorProduct.tmul L (M := (ModuleCat.extendScalars (algebraMap A L)).obj M.carrier)
            (N := (ModuleCat.extendScalars (algebraMap A L)).obj N.carrier)
            (M.frobenius m) (N.frobenius n))) =
      P.frobenius (f (TensorProduct.tmul A (M := M.carrier) (N := N.carrier) m n)))
    (t : (M ⊗ N).carrier) :
    (ModuleCat.extendScalars (algebraMap A L)).map f ((M ⊗ N).frobenius t) =
      P.frobenius (f t) := by
  let g := (ModuleCat.extendScalars (algebraMap A L)).map f
  refine TensorProduct.inductionOn (motive := fun t ↦ g ((M ⊗ N).frobenius t) =
    P.frobenius (f t)) t (fun m n ↦ ?_) fun x y hx hy ↦ ?_
  · exact (congrArg g (tensorObj_frobenius_tmul M N m n)).trans (hf m n)
  · exact ((congrArg g (map_add (M ⊗ N).frobenius x y)).trans (map_add g.hom _ _)).trans <|
      (congrArg₂ (· + ·) hx hy).trans
        ((congrArg P.frobenius (map_add f.hom x y)).trans (map_add P.frobenius _ _)).symm

/-- The Frobenius of a rank-one module on the pure tensors of `L ⊗_A A`. -/
private theorem rankOne_frobenius_eq_tmul (u : Lˣ) (a : A) :
    (rankOne φ ϖ u).frobenius a = (u : L) ⊗ₜ[A,algebraMap A L] (φ a) := by
  rw [rankOne_frobenius_apply, ModuleCat.ExtendScalars.oneTmul_apply]
  exact (ModuleCat.ExtendScalars.smul_tmul _ _ _ _).trans
    (congrArg (· ⊗ₜ[A,algebraMap A L] (φ a)) (mul_one _))

/-- The multiplication `A ⊗ A ≅ A` commutes with the Frobenii of `rankOne ϖ u ⊗ rankOne ϖ v` and of
`rankOne ϖ (u * v)`. -/
theorem map_leftUnitor_rankOne_tensor_frobenius (u v : Lˣ)
    (t : (rankOne φ ϖ u ⊗ rankOne φ ϖ v).carrier) :
    (ModuleCat.extendScalars (algebraMap A L)).map (λ_ (𝟙_ (ModuleCat.{u} A))).hom
        ((rankOne φ ϖ u ⊗ rankOne φ ϖ v).frobenius t) =
      (rankOne φ ϖ (u * v)).frobenius ((λ_ (𝟙_ (ModuleCat.{u} A))).hom t) := by
  refine map_tensorObj_frobenius_of_tmul (M := rankOne φ ϖ u) (N := rankOne φ ϖ v)
    (P := rankOne φ ϖ (u * v)) (λ_ (𝟙_ (ModuleCat.{u} A))).hom (fun (a b : A) ↦ ?_) t
  refine (congrArg _ ((congrArg _ (congrArg₂ (TensorProduct.tmul L
    (M := (ModuleCat.extendScalars (algebraMap A L)).obj (ModuleCat.of A A))
    (N := (ModuleCat.extendScalars (algebraMap A L)).obj (ModuleCat.of A A)))
    (rankOne_frobenius_eq_tmul u a) (rankOne_frobenius_eq_tmul v b))).trans
      (ModuleCat.extendScalars_μ_tmul (algebraMap A L) (ModuleCat.of A A)
        (ModuleCat.of A A) _ _ _ _))).trans ?_
  refine (ModuleCat.ExtendScalars.map_tmul _ _ _ _).trans ?_
  refine Eq.trans ?_ (rankOne_frobenius_eq_tmul (u * v) (a * b)).symm
  rw [map_mul]
  rfl

/-- The tensor product of the rank-one modules of `u` and `v` is that of `u v`. -/
def rankOneTensorIso (u v : Lˣ) :
    rankOne φ ϖ u ⊗ rankOne φ ϖ v ≅ rankOne φ ϖ (u * v) :=
  isoMk (λ_ (𝟙_ (ModuleCat.{u} A)))
    ((map_comp_linearization_hom_iff _).mpr (map_leftUnitor_rankOne_tensor_frobenius u v))

section Twist

variable (d : A) [IsLocalization.Away d L]

/-- Twists add up under the tensor product: `A{m} ⊗ A{n} ≅ A{m + n}`. -/
def twistTensorIso (m n : ℤ) :
    twist φ L ϖ d m ⊗ twist φ L ϖ d n ≅ twist φ L ϖ d (m + n) :=
  rankOneTensorIso _ _ ≪≫ eqToIso (by rw [twist, neg_add, zpow_add])

/-- The twist `A{n}` is invertible, with inverse `A{-n}`. -/
def twistTensorNegIso (n : ℤ) : twist φ L ϖ d n ⊗ twist φ L ϖ d (-n) ≅ 𝟙_ (BKFModule φ L ϖ) :=
  twistTensorIso d n (-n) ≪≫ eqToIso (by rw [add_neg_cancel, twist_zero]) ≪≫ tensorUnitIso.symm

end Twist

end BKFModule

end TauCeti
