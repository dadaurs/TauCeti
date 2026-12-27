/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.SquareBasis
public import TauCeti.RingTheory.Prismatic.NygaardDiagonalBaseChange

-- Use the ordinary scalar actions on the residue rings.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# Transport of the diagonal Frobenius calculation

In a completed square the same permutation and weights work after
scalar extension, with the units mapped to the new base. In particular
the closed spans on the two sides can be compared in the derived category.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal
open scoped Pointwise

universe w w' v u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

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
  [Algebra R A] {ι : Type*} {e : R} {t : ι → ℕ} {u : ι → A} {ρ : ι ≃ ι} {c : ι → Rˣ}
  (b : i.DiagonalBasis d e t u ρ c)

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

attribute [local instance] weightResidueAlgebra

variable [Algebra S B] (hj : j.toRingHom = algebraMap S B)

include b hj hs in
omit [HasDerivedCategory (ModuleCat.{u} A)] [HasDerivedCategory (ModuleCat.{u} B)] in
/-- Base change preserves the full diagonal formula, including unit factors. -/
theorem diagonalBasis_baseChange :
    j.DiagonalBasis (d.map k) (k e) t (fun a ↦ f (u a)) ρ
      (fun a ↦ Units.map k.toRingHom.toMonoidHom (c a)) := by
  have hs' : IsCompleteSquare ((span {(p : R)} ⊔ P₀.ideal).map i.toRingHom) h := by
    rwa [i.map_completionIdeal]
  have hm : (span {(p : S)} ⊔ Q₀.ideal).map j.toRingHom =
      span {(p : B)} ⊔ span {((d.map k).map j).gen} := by
    rw [j.map_completionIdeal, ((d.map k).map j).ideal_eq]
  have hh (r : R) : f (i r) = j (k r) := RingHom.congr_fun h r
  refine ⟨hj, (k.map_frobenius e).symm.trans (congrArg k b.preimage),
    hs'.independent k.map_completionIdeal.le hm (i.weightResidue_smul d)
      (j.weightResidue_smul (d.map k)) b.independent b.span,
    hs'.span_eq_top k.map_completionIdeal.le (i.weightResidue_smul d)
      (j.weightResidue_smul (d.map k)) b.span ?_, ?_⟩
  · rw [← (d.map i).ideal_eq, ← ((d.map k).map j).ideal_eq, f.map_completionIdeal]
  · intro a
    change ψ (f (u a)) = j (k d.gen) ^ t a * (j (k (c a)) * f (u (ρ a)))
    rw [← f.map_frobenius, b.frobenius, map_mul, map_pow, map_mul, hh]
    exact congrArg (fun z ↦ z ^ t a * (j (k (c a)) * f (u (ρ a)))) (hh d.gen)

local notation "γ" => Orientation.map (d.map k) j

include b hj hs hS hQ in
omit [HasDerivedCategory (ModuleCat.{u} A)] [HasDerivedCategory (ModuleCat.{u} B)] in
theorem good_of_diagonal_baseChange :
    GoodForSteps (γ).isRegular (fil ψ Q.ideal)
      (fun n ↦ ⨅ m : ℕ, weightSpan ψ (γ).gen t (fun a ↦ f (u (ρ a))) n ⊔
        (p : B) ^ m • (⊤ : Submodule B (twist ψ (B ⧸ span {(γ).gen})))) :=
  (f.diagonalBasis_baseChange hs d b hj).good hS hQ

include b hj hs hS hQ in
omit [HasDerivedCategory (ModuleCat.{u} A)] [HasDerivedCategory (ModuleCat.{u} B)] in
theorem fil_of_diagonal_baseChange (n : ℕ) :
    (fil ψ Q.ideal n).restrictScalars S =
      ⨅ m : ℕ, Submodule.span S (Set.range (weightLift (k e) t (fun a ↦ f (u a)) n)) ⊔
        ((span {(p : B)} ⊔ span {j (k e)}) ^ m).restrictScalars S := by
  have hh := (f.diagonalBasis_baseChange hs d b hj).presentation.ideal_formula hS hQ n
  rw [← hj] at hh
  exact hh

end TauCeti.Prism.Hom
