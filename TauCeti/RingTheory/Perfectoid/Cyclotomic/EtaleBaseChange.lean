/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleNaturality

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

private theorem cancelBaseChange_map {R : Type*} {D B : Type u} [CommRing R]
    [CommRing D] [CommRing B] [Algebra R D] [Algebra D B] [Algebra R B]
    [IsScalarTower R D B] {T T' : ModuleCat.{u} R} (w : T ⟶ T')
    (s : B) (z : D ⊗[R] T) :
      cancelBaseChange R D B B T' (s ⊗ₜ[D] w.hom.baseChange D z) =
        w.hom.baseChange B (cancelBaseChange R D B B T (s ⊗ₜ[D] z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a t => rw [LinearMap.baseChange_tmul, cancelBaseChange_tmul, cancelBaseChange_tmul,
        LinearMap.baseChange_tmul]
  | add y z hy hz => rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        map_add, map_add, map_add, hy, hz]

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
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s x =>
    have he (z : (ModuleCat.extendScalars c).obj T) :
        (extendScalarsAlgebraMapIso (S := D) T').hom ((ModuleCat.extendScalars c).map w z) =
          w.hom.baseChange D ((extendScalarsAlgebraMapIso (S := D) T).hom z) :=
      ConcreteCategory.congr_hom (extendScalarsAlgebraMapIso_hom_naturality (S := D) w) z
    simp only [changeComparison, LinearMap.baseChange_tmul, LinearEquiv.trans_apply,
      cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul]
    erw [← extendScalars_map_extendScalarsAlgebraMapIso_inv_tmul u, h, he, cancelBaseChange_map w]
    rfl

private theorem changeComparison_sum {R : Type*} {A D B : Type u} [CommRing R]
    [CommRing A] [CommRing D] [CommRing B] [Algebra A D] [Algebra A B] [Algebra R B]
    (c : R →+* D) (j : D →+* B) (ha : algebraMap A B = j.comp (algebraMap A D))
    (hc : algebraMap R B = j.comp c)
    {X X' : ModuleCat.{u} A} {T T' : ModuleCat.{u} R}
    (e : ((extendScalars (algebraMap A D)).obj X) ≃ₗ[D] ((extendScalars c).obj T))
    (e' : ((extendScalars (algebraMap A D)).obj X') ≃ₗ[D] ((extendScalars c).obj T'))
    (w : T ⟶ T') {ι : Type*} [Fintype ι] (m : X) (d : ι → X') (z : ι → D)
    (h : (extendScalars c).map w (e (ExtendScalars.oneTmul (algebraMap A D) X m)) =
      ∑ i, z i • e' (ExtendScalars.oneTmul (algebraMap A D) X' (d i))) :
    w.hom.baseChange B (changeComparison c j ha hc e (1 ⊗ₜ[A] m)) =
      changeComparison c j ha hc e' (∑ i, j (z i) • ((1 : B) ⊗ₜ[A] d i)) := by
  let := c.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq fun a ↦ RingHom.congr_fun ha a
  have : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun a ↦ RingHom.congr_fun hc a
  have he (y : (extendScalars c).obj T) :
      w.hom.baseChange D ((extendScalarsAlgebraMapIso (S := D) T).hom y) =
        (extendScalarsAlgebraMapIso (S := D) T').hom ((extendScalars c).map w y) :=
    (ConcreteCategory.congr_hom (extendScalarsAlgebraMapIso_hom_naturality (S := D) w) y).symm
  have hm (U : ModuleCat.{u} A) (x : U) :
      (extendScalarsAlgebraMapIso (S := D) U).toLinearEquiv.symm (1 ⊗ₜ[A] x) =
        ExtendScalars.oneTmul (algebraMap A D) U x := by
    rw [ExtendScalars.oneTmul_apply]
    exact extendScalarsAlgebraMapIso_inv_tmul U 1 x
  rw [map_sum]
  simp only [map_smul, changeComparison, LinearEquiv.trans_apply, cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul, hm]
  erw [← cancelBaseChange_map w, he, h, map_sum, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

private theorem changeComparison_tmul {R : Type*} {A D B : Type u} [CommRing R]
    [CommRing A] [CommRing D] [CommRing B] [Algebra A D] [Algebra A B] [Algebra R B]
    (c : R →+* D) (j : D →+* B) (ha : algebraMap A B = j.comp (algebraMap A D))
    (hc : algebraMap R B = j.comp c)
    {X : ModuleCat.{u} A} {T : ModuleCat.{u} R}
    (e : ((extendScalars (algebraMap A D)).obj X) ≃ₗ[D] ((extendScalars c).obj T))
    (m : X) (t : T) (z : D)
    (h : e (ExtendScalars.oneTmul (algebraMap A D) X m) = z • ExtendScalars.oneTmul c T t) :
    changeComparison c j ha hc e (1 ⊗ₜ[A] m) = j z ⊗ₜ[R] t := by
  let := c.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq fun a ↦ RingHom.congr_fun ha a
  have : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun a ↦ RingHom.congr_fun hc a
  have hm : (extendScalarsAlgebraMapIso (S := D) X).toLinearEquiv.symm (1 ⊗ₜ[A] m) =
      ExtendScalars.oneTmul (algebraMap A D) X m := by
    rw [ExtendScalars.oneTmul_apply]
    exact extendScalarsAlgebraMapIso_inv_tmul X 1 m
  have ht : (extendScalarsAlgebraMapIso (S := D) T).toLinearEquiv (ExtendScalars.oneTmul c T t) =
      (1 : D) ⊗ₜ[R] t := by
    rw [ExtendScalars.oneTmul_apply]
    exact extendScalarsAlgebraMapIso_hom_tmul T 1 t
  simp only [changeComparison, LinearEquiv.trans_apply, cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul, hm, h, map_smul, ht]
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, cancelBaseChange_tmul,
    Algebra.smul_def, mul_one]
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


/-- A coordinate expansion on the μ-inverted realization specializes to the
same expansion with coefficients mapped to the period algebra. -/
theorem etaleComparisonBaseChange_sum
    {N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p S)} [Module.Free (WittVector p S) N.carrier]
    (B : Type u) [CommRing B] [Algebra (WittVector p S) B] [Algebra ℤ_[p] B]
    (hB : IsUnit (algebraMap (WittVector p S) B (mu p ε)))
    (hc : algebraMap ℤ_[p] B = (algebraMap (WittVector p S) B).comp (padicConstants p S))
    {ι : Type*} [Fintype ι] (m : M.carrier) (d : ι → N.carrier) (z : ι → Localization.Away (mu p ε)) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    let q := IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _ hB
    ∀ w : (etaleRealization j hj).obj M ⟶ (etaleRealization j hj).obj N,
      (extendScalars (a.comp (padicConstants p S))).map w
        (muEtaleEquiv f hf v hv hε M (ExtendScalars.oneTmul a M.carrier m)) =
        ∑ i, z i • muEtaleEquiv f hf v hv hε N (ExtendScalars.oneTmul a N.carrier (d i)) →
      w.hom.baseChange B (etaleComparisonBaseChange f hf v hv hε M B hB hc (1 ⊗ₜ[WittVector p S] m)) =
        etaleComparisonBaseChange f hf v hv hε N B hB hc
          (∑ i, q (z i) • ((1 : B) ⊗ₜ[WittVector p S] d i)) := by
  intro j hj a q w h
  have ha : q.comp a = algebraMap (WittVector p S) B := IsLocalization.Away.lift_comp _ _
  exact changeComparison_sum (a.comp (padicConstants p S)) q ha.symm
    (hc.trans (congrArg (fun r ↦ r.comp (padicConstants p S)) ha.symm))
    (muEtaleEquiv f hf v hv hε M) (muEtaleEquiv f hf v hv hε N) w m d z h

/-- A single comparison coefficient is carried to its image in the period algebra. -/
theorem etaleComparisonBaseChange_tmul (B : Type u) [CommRing B] [Algebra (WittVector p S) B]
    [Algebra ℤ_[p] B] (hB : IsUnit (algebraMap (WittVector p S) B (mu p ε)))
    (hc : algebraMap ℤ_[p] B = (algebraMap (WittVector p S) B).comp (padicConstants p S))
    (m : M.carrier) (z : Localization.Away (mu p ε)) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    let q := IsLocalization.Away.lift (S := Localization.Away (mu p ε)) _ hB
    ∀ t : (etaleRealization j hj).obj M,
      muEtaleEquiv f hf v hv hε M (ExtendScalars.oneTmul a M.carrier m) =
        z • ExtendScalars.oneTmul (a.comp (padicConstants p S)) ((etaleRealization j hj).obj M) t →
      etaleComparisonBaseChange f hf v hv hε M B hB hc (1 ⊗ₜ[WittVector p S] m) =
        q z ⊗ₜ[ℤ_[p]] t := by
  intro j hj a q t h
  have ha : q.comp a = algebraMap (WittVector p S) B := IsLocalization.Away.lift_comp _ _
  exact changeComparison_tmul (a.comp (padicConstants p S)) q ha.symm
    (hc.trans (congrArg (fun r ↦ r.comp (padicConstants p S)) ha.symm))
    (muEtaleEquiv f hf v hv hε M) m t z h

end TauCeti.Perfectoid
