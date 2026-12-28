/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleTensor
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleBaseChange

/-!
# The tensor comparison over a period algebra

Specializing the μ-inverted comparison preserves its compatibility with
products. This yields a tensor formula for the comparison over the de Rham
period field without choosing bases.
-/

public section

noncomputable section

open CategoryTheory ModuleCat ModuleCat.ExtendScalars TensorProduct.AlgebraTensorModule
open scoped TensorProduct MonoidalCategory

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)
  (M N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p S)) [Module.Free (WittVector p S) M.carrier]
  [Module.Free (WittVector p S) N.carrier]
  (B : Type u) [CommRing B] [Algebra (WittVector p S) B] [Algebra ℤ_[p] B]
  (hB : IsUnit (algebraMap (WittVector p S) B (mu p ε)))
  (hc : algebraMap ℤ_[p] B = (algebraMap (WittVector p S) B).comp (padicConstants p S))

/-- On original generators the comparison takes simple tensors to products in
the scalar extension of the étale realization. -/
theorem etaleComparisonBaseChange_one_tmul_tmul (m : M.carrier) (n : N.carrier) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let T := etaleRealization j hj
    etaleComparisonBaseChange f hf v hv hε (M ⊗ N) B hB hc
      (1 ⊗ₜ[WittVector p S] (m ⊗ₜ[WittVector p S] n)) =
    (etaleRealizationTensorIso j hj M N).hom.hom.baseChange B
      (tmulBaseChange ℤ_[p] B (T.obj M) (T.obj N)
        (etaleComparisonBaseChange f hf v hv hε M B hB hc (1 ⊗ₜ[WittVector p S] m))
        (etaleComparisonBaseChange f hf v hv hε N B hB hc (1 ⊗ₜ[WittVector p S] n))) := by
  intro j hj T
  let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
  let c := a.comp (padicConstants p S)
  let q := IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _ hB
  have ha : q.comp a = algebraMap (WittVector p S) B := IsLocalization.Away.lift_comp _ _
  have hr : algebraMap ℤ_[p] B = q.comp c :=
    hc.trans (congrArg (fun r ↦ r.comp (padicConstants p S)) ha.symm)
  have he (U : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S)) [Module.Free (WittVector p S) U.carrier] (u : U.carrier) :
      specialize c q hr (T.obj U)
          (muEtaleEquiv f hf v hv hε U (oneTmul a U.carrier u)) =
        etaleComparisonBaseChange f hf v hv hε U B hB hc (1 ⊗ₜ[WittVector p S] u) := by
    have he' := etaleComparisonBaseChange_specialize f hf v hv hε U B hB hc
      (oneTmul a U.carrier u)
    erw [specialize_oneTmul] at he'
    exact he'.symm
  have h := congrArg (specialize c q hr (T.obj (M ⊗ N)))
    (muEtaleEquiv_tensor f hf v hv hε M N (oneTmul a M.carrier m) (oneTmul a N.carrier n))
  erw [bilinear_oneTmul, he (M ⊗ N),
    specialize_bilinear c q hr (X := T.obj M) (Y := T.obj N) (Z := T.obj (M ⊗ N)), he M, he N] at h
  exact h

/-- The tensor comparison square after extension to a period algebra. -/
theorem etaleComparisonBaseChange_tensor :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let T := etaleRealization j hj
    ∀ (x : B ⊗[WittVector p S] M.carrier) (y : B ⊗[WittVector p S] N.carrier),
      etaleComparisonBaseChange f hf v hv hε (M ⊗ N) B hB hc
        (tmulBaseChange (WittVector p S) B M.carrier N.carrier x y) =
      (etaleRealizationTensorIso j hj M N).hom.hom.baseChange B
        (tmulBaseChange ℤ_[p] B (T.obj M) (T.obj N)
          (etaleComparisonBaseChange f hf v hv hε M B hB hc x)
          (etaleComparisonBaseChange f hf v hv hε N B hB hc y)) := by
  intro j hj T x y
  let e := etaleComparisonBaseChange f hf v hv hε M B hB hc
  let d := etaleComparisonBaseChange f hf v hv hε N B hB hc
  let g := etaleComparisonBaseChange f hf v hv hε (M ⊗ N) B hB hc
  let r := (etaleRealizationTensorIso j hj M N).hom.hom.baseChange B
  have h : (tmulBaseChange (WittVector p S) B M.carrier N.carrier).compr₂ g.toLinearMap =
      ((tmulBaseChange ℤ_[p] B (T.obj M) (T.obj N)).compl₁₂ e.toLinearMap d.toLinearMap).compr₂ r := by
    refine LinearMap.ext_one_tmul₂ fun m n ↦ ?_
    rw [LinearMap.compr₂_apply, tmulBaseChange_apply, distribBaseChange_symm_tmul, one_mul]
    exact etaleComparisonBaseChange_one_tmul_tmul f hf v hv hε M N B hB hc m n
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

end TauCeti.Perfectoid
