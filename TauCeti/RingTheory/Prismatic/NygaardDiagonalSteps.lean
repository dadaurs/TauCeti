/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardDiagonalTransport
public import TauCeti.RingTheory.Prismatic.NygaardStepRange

/-!
# Completed base change of the closed weighted steps

Construct the isomorphism on the closed steps, with compatibility on
degree zero with the map of twisted reductions. The closed submodules
are given by the weighted coordinates, before identifying them with any
geometrically constructed conjugate filtration.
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


/-- The closed step determined by the first weights up to degree `n`. -/
abbrev closedWeightedStep {D : Prism p A} (a : D.Orientation)
    (w : ι → ℕ) (x : ι → A) (n : ℕ) :=
  ⨅ m : ℕ, weightSpan φ a.gen w x n ⊔
    (p : A) ^ m • (⊤ : Submodule A (twist φ (A ⧸ span {a.gen})))

variable [Algebra S B] (hj : j.toRingHom = algebraMap S B)

local notation "γ" => Orientation.map (d.map k) j
local notation "C" => closedWeightedStep δ t (fun a ↦ u (ρ a))
local notation "D" => closedWeightedStep ε t (fun a ↦ f (u (ρ a)))

include b hs hj hS hQ in
omit [HasDerivedCategory (ModuleCat.{u} A)] [HasDerivedCategory (ModuleCat.{u} B)] in
theorem dividedImage_eq_closed_of_diagonal (n : ℕ) : (ε).dividedImage n = D n := by
  have he : ε = γ := Orientation.ext (RingHom.congr_fun h d.gen)
  rw [he]
  exact (goodForSteps_iff.mp (f.good_of_diagonal_baseChange hS hs d hQ b hj)).2 n

/-- The closed steps themselves commute with derived completed extension.
The comparison records the inclusion into the twisted reduction. -/
def compareDiagonalSteps (n : ℕ) :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    StepComparison (f.nygaardTransport δ) (δ).isRegular (C n) (D n) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have sq := f.discreteFibre_of_diagonal hR hs d hP hQ b
  have hf := b.flatDividedFibre hR hP
  have hc := f.isGE_image_of_fibre hR d hP sq hf
  have hq := f.isGE_cokernel_of_fibre hR d sq hf
  have hC : (δ).dividedImage n = C n := (goodForSteps_iff.mp (b.good hR hP)).2 n
  have hD := f.dividedImage_eq_closed_of_diagonal hS hs d hQ b hj n
  rw [← hC, ← hD]
  refine StepComparison.ofRange _ _ _ _ (hc n) (hq n) ?_
  exact (range_grDividedFrobenius_transport (δ).isRegular (δ).dividedImage (fun _ ↦ rfl)
    (f.nygaardTransport δ) (ε).isRegular hc hq n).symm

omit [HasDerivedCategory (ModuleCat.{u} A)] [Algebra R A] in
theorem closedWeightedStep_mono {P : Prism p A} (a : P.Orientation)
    (w : ι → ℕ) (x : ι → A) : Monotone (closedWeightedStep a w x) := by
  intro n m hnm
  apply iInf_mono
  intro r
  refine sup_le_sup ?_ le_rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  exact Submodule.subset_span ⟨⟨s.val, s.property.trans hnm⟩, rfl⟩

local notation "E" => f.compareDiagonalSteps hR hS hs d hP hQ b hj

/-- Compatibility of the comparison maps as the weight cutoff increases. -/
theorem compareDiagonalSteps_naturality {n m : ℕ} (hnm : n ≤ m) :
    (transport f.completedExtension).map (ModuleCat.ofHom (Submodule.inclusion
      (show C n ≤ C m from closedWeightedStep_mono _ _ _ hnm))) ≫ (E m).iso.hom =
      (E n).iso.hom ≫ (singleFunctor _ 0).map (ModuleCat.ofHom (Submodule.inclusion
        (show D n ≤ D m from closedWeightedStep_mono _ _ _ hnm))) :=
  (E n).naturality (E m) _ _

end TauCeti.Prism.Hom
