/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleEquiv

/-!
# Base change of the étale comparison

Every compatible coefficient algebra in which μ is a unit inherits the comparison
between the original finite free BKF module and its integral étale realization.
This is the scalar extension needed to construct the de Rham lattice.
-/

public section

noncomputable section

open ModuleCat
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

end TauCeti.Perfectoid
