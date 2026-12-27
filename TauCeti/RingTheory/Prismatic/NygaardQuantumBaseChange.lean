/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumBasis

/-!
# Completed base change from quantum monomials

The one-coordinate input is supplied only on the source, as a residue
basis and integral monomial equations. It yields derived comparisons
over a completed square of prisms and also transports the quantum
monomial description to the target.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard.Coordinate

variable {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} (f : A →+* B) (Y : Perfection A p)

/-- Map the compatible powers without assuming characteristic `p`. -/
def mapRoots : Perfection B p :=
  ⟨fun n ↦ f (Y.val n), fun n ↦ by rw [← map_pow, Y.property]⟩

theorem value_mapRoots [NeZero p] (i : exponents p) : value (mapRoots f Y) i = f (value Y i) := by
  obtain ⟨n, a, rfl⟩ := exists_fraction p i
  rw [value_fraction, value_fraction, map_pow]
  rfl

end TauCeti.Prismatic.Nygaard.Coordinate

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
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)

include hR hP hs b in
omit [HasDerivedCategory (ModuleCat.{u} A)] [HasDerivedCategory (ModuleCat.{u} B)] in
theorem quantumBasis_baseChange [Algebra S B] (hj : j.toRingHom = algebraMap S B) :
    j.QuantumBasis (d.map k) (k q) (mapRoots f.toRingHom Y) (fun a ↦ f (u a)) := by
  obtain ⟨_, _, ha⟩ := b.diagonal hR hP
  have ha' := f.diagonalBasis_baseChange hs d ha hj
  have hh : f (i q) = j (k q) := RingHom.congr_fun h q
  refine ⟨hj, ?_, ?_, ?_, ha'.independent, ha'.span⟩
  · rw [← k.map_frobenius, b.parameter, map_pow]
  · change k d.gen = _
    rw [b.orientation, QCrys.map_qInteger]
  · intro a
    rw [value_mapRoots, ← b.monomial]
    change _ = f (qFactorial (i q) (weight a) * u a)
    rw [map_mul, map_qFactorial, hh]

/-- Completed base change of the ideal from the raw coordinate calculation. -/
def nygaardIsoOfQuantumBasis (n : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal n)) :=
  let e := (b.diagonal hR hP).choose_spec.choose_spec
  f.nygaardIsoOfDiagonalBasis hR hS hs d hP hQ e n

/-- Completed base change of the Nygaard grade. -/
def nygaardGrIsoOfQuantumBasis (n : ℕ) :
    (transport f.completedExtension).obj (.of A (gr φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (gr ψ Q.ideal n)) :=
  let e := (b.diagonal hR hP).choose_spec.choose_spec
  f.nygaardGrIsoOfDiagonalBasis hR hS hs d hP hQ e n

include hR hS hs hP hQ b in
theorem isIso_power_of_quantum (m n : ℕ) [HasDerivedCategory.{v} (ModuleCat.{u} (B ⧸ J ^ m))] :
    IsIso ((derivedExtendScalars (Ideal.Quotient.mk (J ^ m))).map
      (derivedFilMap f.comp_frobenius f.map_ideal_le n)) :=
  f.isIso_power_of_diagonal hR hS hs d hP hQ (b.diagonal hR hP).choose_spec.choose_spec m n

include hR hS hs hP hQ b in
theorem isIso_limit_of_quantum (n : ℕ) [HasDerivedCategory.{v} (ModuleTower.{u} B)] :
    IsIso ((powerQuotientLimit (p : B) ⋙ powerQuotientLimit (ε).gen).map
      (derivedFilMap f.comp_frobenius f.map_ideal_le n)) :=
  f.isIso_limit_of_diagonal hR hS hs d hP hQ (b.diagonal hR hP).choose_spec.choose_spec n

end TauCeti.Prism.Hom
