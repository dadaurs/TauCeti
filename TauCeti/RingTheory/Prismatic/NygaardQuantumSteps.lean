/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumBaseChange

-- Evaluate the transported variable on the given root system.
import all TauCeti.RingTheory.Prismatic.NygaardQuantumBaseChange

/-!
# Completed comparison on filtrations with cyclic divided-power grades

Compare two independently given systems of steps in the twisted
reductions. The degree-zero and divided-power laws on the grades
are the filtration inputs. Their base change isomorphism is a conclusion.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

namespace TauCeti.Prismatic.Nygaard

variable {A : Type*} [CommRing A]

/-- Generation on successive quotients and the divided-power identity in
each quotient, for a specified lift of the degree-one generator. -/
structure CyclicDividedGrades (φ : A →+* A) (d x : A)
    (W : ℕ → Submodule A (twist φ (A ⧸ span {d}))) : Prop where
  zero : W 0 = Submodule.span A
    {(show twist φ (A ⧸ span {d}) from Ideal.Quotient.mk (span {d}) 1)}
  succ : ∀ n, ∃ g : twist φ (A ⧸ span {d}), W (n + 1) = W n ⊔ Submodule.span A {g} ∧
    ((n + 1).factorial : A) • g - (show twist φ (A ⧸ span {d}) from
      Ideal.Quotient.mk (span {d}) (x ^ (n + 1))) ∈ W n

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
  {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map i).gen}))}
  {D : ℕ → Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {((d.map i).map f).gen}))}
  (hc : CyclicDividedGrades (DeltaRing.frobenius p A) (d.map i).gen x C)
  (hd : CyclicDividedGrades (DeltaRing.frobenius p B) ((d.map i).map f).gen (f x) D)

include b hs hR hS hP hQ hj hx hd in
omit [HasDerivedCategory (ModuleCat.{u} A)] [HasDerivedCategory (ModuleCat.{u} B)] in
theorem good_target_of_quantum : GoodForSteps (ε).isRegular (fil ψ Q.ideal) D := by
  have hγ : ε = (d.map k).map j := Orientation.ext (RingHom.congr_fun h d.gen)
  have hb := f.quantumBasis_baseChange hR hs d hP b hj
  have hy : (mapRoots f.toRingHom Y).val 0 ^ p = ((d.map k).map j).gen * f x := by
    change f (Y.val 0) ^ p = _
    rw [← map_pow, hx, map_mul, ← hγ]
    rfl
  revert hd
  revert D
  rw [hγ]
  intro D hd
  choose g hg hp using hd.succ
  exact hb.good hS hQ hy D hd.zero g hg hp

/-- Derived completed transport of the actual steps with their inclusions. -/
def compareQuantumSteps (n : ℕ) :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    StepComparison (f.nygaardTransport δ) (δ).isRegular (C n) (D n) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  choose g hg hp using hc.succ
  have hC := (goodForSteps_iff.mp (b.good hR hP hx C hc.zero g hg hp)).2 n
  have hD := (goodForSteps_iff.mp (f.good_target_of_quantum hR hS hs d hP hQ b hj hx hd)).2 n
  let a := (b.diagonal hR hP).choose_spec.choose_spec
  have H := (goodForSteps_iff.mp (a.good hR hP)).2 n
  have H' := f.dividedImage_eq_closed_of_diagonal hS hs d hQ a hj n
  rw [← hC, ← hD, H]
  change StepComparison _ _ _ ((ε).dividedImage n)
  rw [H']
  exact f.compareDiagonalSteps hR hS hs d hP hQ a hj n

include b hs hR hS hP hQ hj hx hc hd in
/-- Property (3) in the coordinate case with graded divided-power input. -/
theorem good_transport_of_quantum :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    GoodForSteps (ε).isRegular (f.transportedIdeals δ (fil φ P.ideal)) D := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  choose g hg hp using hc.succ
  exact f.good_transportedIdeals δ (b.good hR hP hx C hc.zero g hg hp)
    (f.compareQuantumSteps hR hS hs d hP hQ b hj hx hc hd)

end TauCeti.Prism.Hom
