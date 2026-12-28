/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleNaturality
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Specialize

/-!
# Base change of the étale comparison

Every compatible coefficient algebra in which μ is a unit inherits the comparison
between the original finite free BKF module and its integral étale realization.
This is the scalar extension needed to construct the de Rham lattice.
-/

public section

noncomputable section

open ModuleCat CategoryTheory
open scoped TensorProduct

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector TensorProduct.AlgebraTensorModule

private def changeComparison {R : Type*} {A D B : Type u} [CommRing R] [CommRing A]
    [CommRing D] [CommRing B] [Algebra A D] [Algebra A B] [Algebra R B]
    (c : R →+* D) (j : D →+* B) (ha : algebraMap A B = j.comp (algebraMap A D))
    (hc : algebraMap R B = j.comp c)
    {X : ModuleCat.{u} A} {T : ModuleCat.{u} R}
    (e : ((ModuleCat.extendScalars (algebraMap A D)).obj X) ≃ₗ[D]
      ((ModuleCat.extendScalars c).obj T)) :
    (B ⊗[A] X) ≃ₗ[B] (B ⊗[R] T) :=
  letI := c.toAlgebra
  letI := j.toAlgebra
  haveI : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq fun z ↦ RingHom.congr_fun ha z
  haveI : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun z ↦ RingHom.congr_fun hc z
  let e' : (D ⊗[A] X) ≃ₗ[D] (D ⊗[R] T) :=
    (extendScalarsAlgebraMapIso (S := D) X).toLinearEquiv.symm.trans
      (e.trans (extendScalarsAlgebraMapIso (S := D) T).toLinearEquiv)
  (cancelBaseChange A D B B X).symm.trans
    ((e'.baseChange D B _ _).trans (cancelBaseChange R D B B T))

private theorem changeComparison_naturality {R : Type*} {A D B : Type u} [CommRing R]
    [CommRing A] [CommRing D] [CommRing B] [Algebra A D] [Algebra A B] [Algebra R B]
    (c : R →+* D) (j : D →+* B) (ha : algebraMap A B = j.comp (algebraMap A D))
    (hc : algebraMap R B = j.comp c)
    {X X' : ModuleCat.{u} A} {T T' : ModuleCat.{u} R}
    (e : ((ModuleCat.extendScalars (algebraMap A D)).obj X) ≃ₗ[D]
      ((ModuleCat.extendScalars c).obj T))
    (e' : ((ModuleCat.extendScalars (algebraMap A D)).obj X') ≃ₗ[D]
      ((ModuleCat.extendScalars c).obj T'))
    (u : X ⟶ X') (w : T ⟶ T')
    (h : ∀ x, e' ((ModuleCat.extendScalars (algebraMap A D)).map u x) =
      (ModuleCat.extendScalars c).map w (e x)) (x : B ⊗[A] X) :
    changeComparison c j ha hc e' (u.hom.baseChange B x) =
      w.hom.baseChange B (changeComparison c j ha hc e x) := by
  let := c.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq fun z ↦ RingHom.congr_fun ha z
  have : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun z ↦ RingHom.congr_fun hc z
  have hw (s : B) (z : D ⊗[R] T) :
      cancelBaseChange R D B B T' (s ⊗ₜ[D] w.hom.baseChange D z) =
        w.hom.baseChange B (cancelBaseChange R D B B T (s ⊗ₜ[D] z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a t => rw [LinearMap.baseChange_tmul, cancelBaseChange_tmul, cancelBaseChange_tmul,
        LinearMap.baseChange_tmul]
    | add y z hy hz => rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        map_add, map_add, map_add, hy, hz]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s x =>
    have he (z : (ModuleCat.extendScalars c).obj T) :
        (extendScalarsAlgebraMapIso (S := D) T').hom ((ModuleCat.extendScalars c).map w z) =
          w.hom.baseChange D ((extendScalarsAlgebraMapIso (S := D) T).hom z) :=
      ConcreteCategory.congr_hom (extendScalarsAlgebraMapIso_hom_naturality (S := D) w) z
    simp only [changeComparison, LinearMap.baseChange_tmul, LinearEquiv.trans_apply,
      cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul]
    erw [← extendScalars_map_extendScalarsAlgebraMapIso_inv_tmul u, h, he, hw]
    rfl

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)
  (M : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p S)) [Module.Free (WittVector p S) M.carrier]

/-- Base change of the μ-inverted comparison to a compatible algebra. -/
def etaleComparisonBaseChange (B : Type u) [CommRing B] [Algebra (WittVector p S) B]
    [Algebra ℤ_[p] B] (hB : IsUnit (algebraMap (WittVector p S) B (mu p ε)))
    (hc : algebraMap ℤ_[p] B = (algebraMap (WittVector p S) B).comp (padicConstants p S)) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    (B ⊗[WittVector p S] M.carrier) ≃ₗ[B] (B ⊗[ℤ_[p]] (etaleRealization j hj).obj M) :=
  let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
  let q := IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _ hB
  have ha : q.comp a = algebraMap (WittVector p S) B := IsLocalization.Away.lift_comp _ _
  changeComparison (a.comp (padicConstants p S)) q ha.symm
    (hc.trans (congrArg (fun r ↦ r.comp (padicConstants p S)) ha.symm))
    (muEtaleEquiv f hf v hv hε M)

private theorem changeComparison_specialize {R : Type*} {A D B : Type u} [CommRing R]
    [CommRing A] [CommRing D] [CommRing B] [Algebra A D] [Algebra A B] [Algebra R B]
    (c : R →+* D) (j : D →+* B) (ha : algebraMap A B = j.comp (algebraMap A D))
    (hc : algebraMap R B = j.comp c)
    {X : ModuleCat.{u} A} {T : ModuleCat.{u} R}
    (e : ((extendScalars (algebraMap A D)).obj X) ≃ₗ[D] ((extendScalars c).obj T))
    (x : (extendScalars (algebraMap A D)).obj X) :
    changeComparison c j ha hc e (ExtendScalars.specialize (algebraMap A D) j ha X x) =
      ExtendScalars.specialize c j hc T (e x) := by
  let := c.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq fun z ↦ RingHom.congr_fun ha z
  have : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun z ↦ RingHom.congr_fun hc z
  suffices h : (changeComparison c j ha hc e).toLinearMap.comp
      (ExtendScalars.specialize (algebraMap A D) j ha X) =
      (ExtendScalars.specialize c j hc T).comp e.toLinearMap from LinearMap.congr_fun h x
  refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul (algebraMap A D) X) fun m ↦ ?_
  have hm : (extendScalarsAlgebraMapIso (S := D) X).toLinearEquiv.symm (1 ⊗ₜ[A] m) =
      ExtendScalars.oneTmul (algebraMap A D) X m := by
    rw [ExtendScalars.oneTmul_apply]
    exact extendScalarsAlgebraMapIso_inv_tmul X (1 : D) m
  simp only [LinearMap.comp_apply, ExtendScalars.specialize_oneTmul, LinearEquiv.coe_toLinearMap,
    changeComparison, LinearEquiv.trans_apply, cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul, hm]
  rw [ExtendScalars.specialize_apply]
  rfl

/-- The comparison over a period algebra agrees with specializing the μ-inverted
comparison, on all vectors of the μ-localized original module. -/
theorem etaleComparisonBaseChange_specialize (B : Type u) [CommRing B]
    [Algebra (WittVector p S) B] [Algebra ℤ_[p] B]
    (hB : IsUnit (algebraMap (WittVector p S) B (mu p ε)))
    (hc : algebraMap ℤ_[p] B = (algebraMap (WittVector p S) B).comp (padicConstants p S)) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    let q := IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _ hB
    have ha : q.comp a = algebraMap (WittVector p S) B := IsLocalization.Away.lift_comp _ _
    ∀ x, etaleComparisonBaseChange f hf v hv hε M B hB hc
        (ExtendScalars.specialize a q ha.symm M.carrier x) =
      ExtendScalars.specialize (a.comp (padicConstants p S)) q
        (hc.trans (congrArg (fun r ↦ r.comp (padicConstants p S)) ha.symm))
        ((etaleRealization j hj).obj M) (muEtaleEquiv f hf v hv hε M x) := by
  intro _ _ a q ha x
  exact changeComparison_specialize (a.comp (padicConstants p S)) q ha.symm
    (hc.trans (congrArg (fun r ↦ r.comp (padicConstants p S)) ha.symm))
    (muEtaleEquiv f hf v hv hε M) x

/-- Scalar extension of the comparison commutes with BKF morphisms. -/
theorem etaleComparisonBaseChange_naturality
    {N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S)} [Module.Free (WittVector p S) N.carrier] (u : M ⟶ N)
    (B : Type u) [CommRing B] [Algebra (WittVector p S) B] [Algebra ℤ_[p] B]
    (hB : IsUnit (algebraMap (WittVector p S) B (mu p ε)))
    (hc : algebraMap ℤ_[p] B = (algebraMap (WittVector p S) B).comp (padicConstants p S)) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    ∀ x, etaleComparisonBaseChange f hf v hv hε N B hB hc (u.hom.hom.hom.baseChange B x) =
      ((etaleRealization j hj).map u).hom.baseChange B
        (etaleComparisonBaseChange f hf v hv hε M B hB hc x) := by
  intro j hj x
  let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
  let q := IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _ hB
  have ha : q.comp a = algebraMap (WittVector p S) B := IsLocalization.Away.lift_comp _ _
  exact changeComparison_naturality (a.comp (padicConstants p S)) q ha.symm
    (hc.trans (congrArg (fun r ↦ r.comp (padicConstants p S)) ha.symm))
    (muEtaleEquiv f hf v hv hε M) (muEtaleEquiv f hf v hv hε N) u.hom.hom
    ((etaleRealization j hj).map u) (muEtaleEquiv_naturality f hf v hv hε u) x

end TauCeti.Perfectoid
