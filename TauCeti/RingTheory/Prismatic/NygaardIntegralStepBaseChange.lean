/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardIntegralStep

-- Evaluate the transported root and the generators of the integral step.
import all TauCeti.RingTheory.Prismatic.NygaardQuantumBaseChange
import all TauCeti.RingTheory.Prismatic.NygaardIntegralStep

/-!
# Completed transport of the integral divided-power filtration

Assume quantum coordinates only on the source. The intrinsic
filtration by integral divided powers on the target is obtained
by derived completed transport. No graded comparison is assumed.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

namespace TauCeti.Prismatic.Nygaard

theorem integralStep_mono {A : Type*} [CommRing A] (φ : A →+* A) (d x : A) :
    Monotone (integralStep φ d x) := by
  intro n m h
  apply Submodule.span_mono
  rintro _ ⟨i, hi, he⟩
  exact ⟨i, hi.trans h, he⟩

end TauCeti.Prismatic.Nygaard

universe w w' v u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R S A B : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  (hR : DeltaRing.IsPerfect p R) (hS : DeltaRing.IsPerfect p S)
  {h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom}
  (hs : IsCompleteSquare (span {(p : A)} ⊔ P.ideal) h)
  (d : P₀.Orientation) (hP : P.IsTransversal) (hQ : Q.IsTransversal)
  [Algebra R A] {q : R} {Y : Perfection A p} {u : exponents p → A}
  (b : i.QuantumBasis d q Y u)

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

variable [Algebra S B] (hj : j.toRingHom = algebraMap S B)
  {x : A} (hx : Y.val 0 ^ p = (d.map i).gen * x)

local notation "C" => integralStep φ (Orientation.gen δ) x
local notation "D" => integralStep ψ (Orientation.gen ε) (f x)

include b hs hR hS hP hQ hj hx in
omit [HasDerivedCategory (ModuleCat.{u} A)] [HasDerivedCategory (ModuleCat.{u} B)] in
theorem integralStep_cyclic_target : CyclicDividedGrades ψ (ε).gen (f x) D := by
  have hγ : ε = (d.map k).map j := Orientation.ext (RingHom.congr_fun h d.gen)
  have hb := f.quantumBasis_baseChange hR hs d hP b hj
  have hy : (mapRoots f.toRingHom Y).val 0 ^ p = ((d.map k).map j).gen * f x := by
    change f (Y.val 0) ^ p = _
    rw [← map_pow, hx, map_mul, ← hγ]
    rfl
  rw [hγ]
  exact hb.integralStep_cyclic hS hQ hy

/-- The derived completed comparison, including the map to the reduction. -/
def compareIntegralSteps (n : ℕ) :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    StepComparison (f.nygaardTransport δ) (δ).isRegular (C n) (D n) :=
  f.compareQuantumSteps hR hS hs d hP hQ b hj hx (b.integralStep_cyclic hR hP hx)
    (f.integralStep_cyclic_target hR hS hs d hP hQ b hj hx) n

local notation "E" => f.compareIntegralSteps hR hS hs d hP hQ b hj hx

theorem compareIntegralSteps_naturality {n m : ℕ} (hnm : n ≤ m) :
    (transport f.completedExtension).map (ModuleCat.ofHom (Submodule.inclusion
      (show C n ≤ C m from integralStep_mono _ _ _ hnm))) ≫ (E m).iso.hom =
      (E n).iso.hom ≫ (singleFunctor _ 0).map (ModuleCat.ofHom (Submodule.inclusion
        (show D n ≤ D m from integralStep_mono _ _ _ hnm))) :=
  (E n).naturality (E m) _ _

include b hs hR hS hP hQ hj hx in
theorem good_transport_of_integralStep :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    GoodForSteps (ε).isRegular (f.transportedIdeals δ (fil φ P.ideal)) D :=
  f.good_transport_of_quantum hR hS hs d hP hQ b hj hx (b.integralStep_cyclic hR hP hx)
    (f.integralStep_cyclic_target hR hS hs d hP hQ b hj hx)

end TauCeti.Prism.Hom
