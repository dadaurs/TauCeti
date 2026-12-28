/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGradeBaseChange
public import TauCeti.RingTheory.Prismatic.NygaardFlatGradesCokernel
public import TauCeti.RingTheory.Prismatic.NygaardGoodTransport
public import TauCeti.RingTheory.Prismatic.NygaardBoundedStep

-- Expand the source values inside the span.
import all TauCeti.RingTheory.Prismatic.NygaardDividedImage
-- Compute the unit of the canonical transport.
import all TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange

/-!
# Good filtrations transported from flat residue grades

Define the target steps directly as adic closures of spans with
the target Frobenius action. They compare with the completed tensor
products, and give the divided images of the transported ideals.
No flatness of the change of base or prescribed target steps enter.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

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

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "W" => twist ψ (B ⧸ span (singleton (Orientation.gen ε)))

/-- Closed span in the twisted target reduction. -/
def closedStep (t : P.Orientation) (D : Submodule A (twist φ (A ⧸ span {t.gen}))) :
    Submodule B (twist ψ (B ⧸ span {(t.map f).gen})) :=
  ⨅ m : ℕ, Submodule.span B (Set.range (fun x : D ↦
    (show twist ψ (B ⧸ span {(t.map f).gen}) from
      twistQuotientMap f.comp_frobenius t.gen x.val))) ⊔ J ^ m • ⊤

omit [HasDerivedCategory (ModuleCat A)] [HasDerivedCategory (ModuleCat B)] in
theorem closedStep_dividedImage (n : ℕ) :
    f.closedStep δ ((δ).dividedImage n) =
      ⨅ m : ℕ, dividedImageSpan f.comp_frobenius (δ).isRegular n ⊔
        J ^ m • (⊤ : Submodule B W) := by
  unfold closedStep dividedImageSpan
  congr 1
  funext m
  congr 2
  ext x
  constructor
  · rintro ⟨⟨y, z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨_, z, rfl⟩, rfl⟩

attribute [local instance] weightResidueAlgebra stepAlgebra

variable {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map i).gen}))}
  (a : i.ResidueGrades d C) {L : ℕ → Ideal A} (hl : GoodForSteps (d.map i).isRegular L C)

include hR hS hs hP hQ a hl in
/-- The target image is closed by regularity of the transported cokernel. -/
theorem closedStep_eq_dividedImage (n : ℕ) :
    f.closedStep δ (C n) = (ε).dividedImage n := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have hc : ∀ n, (δ).dividedImage n = C n := (goodForSteps_iff.mp hl).2
  obtain ⟨e, he⟩ := hR.bijective.surjective d.gen
  have sq := f.discreteFibre_of_grades hR hs d hP hQ a he
  have hf := a.flatDividedFibre hR he hc
  have ht := f.regular_cokernel_of_fibre hR hS hs d hP sq hf n
  have ht' := congrFun (transportIdeal_eq_fil (δ).isRegular (δ).dividedImage (fun _ ↦ rfl)
    (f.nygaardTransport δ) (ε).isRegular
    (f.isGE_image_of_fibre hR d hP sq hf) (f.isGE_cokernel_of_fibre hR d sq hf)) n
  rw [← hc n, closedStep_dividedImage]
  refine iInf_dividedImageSpan_sup_pow f.comp_frobenius
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) Q.isDerivedComplete Q.le_comap_frobenius
    (δ).isRegular (ε).isRegular n ht' ?_
  have hu : ψ (f (i e)) = (ε).gen := by
    rw [← f.map_frobenius, ← i.map_frobenius, he]
    rfl
  have hbound : ∀ x : W ⧸ (ε).dividedImage n,
      (p : B) ^ (0 + 1) • x = 0 → (p : B) ^ 0 • x = 0 := by
    simpa using isSMulRegular_iff_right_eq_zero_of_smul.mp ht
  exact (ε).isHausdorff_twist_quotient hu _ ((ε).isDerivedComplete_dividedImage n) hbound

/-- The comparison with the closed span respects the map into the
twisted reduction, including its semilinear scalar action. -/
def stepComparisonOfGrades (n : ℕ) :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    StepComparison (f.nygaardTransport δ) (δ).isRegular (C n) (f.closedStep δ (C n)) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have hc : ∀ n, (δ).dividedImage n = C n := (goodForSteps_iff.mp hl).2
  have he := (hR.bijective.surjective d.gen).choose_spec
  rw [f.closedStep_eq_dividedImage hR hS hs d hP hQ a hl n, ← hc n]
  exact f.stepComparisonOfFibre hR hS hs d hP (f.discreteFibre_of_grades hR hs d hP hQ a he)
    (a.flatDividedFibre hR he hc) n

include hR hS hs hP hQ a hl in
theorem good_closedSteps :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    GoodForSteps (ε).isRegular (f.transportedIdeals δ L) (f.closedStep δ ∘ C) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  exact f.good_transportedIdeals δ hl (f.stepComparisonOfGrades hR hS hs d hP hQ a hl)

/-- Each completed derived tensor is the image ideal in degree zero. -/
def idealIsoOfGrades (n : ℕ) :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    (transport f.completedExtension).obj (.of A (L n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (f.transportedIdeals δ L n)) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  exact f.goodTransportIso δ hl (f.stepComparisonOfGrades hR hS hs d hP hQ a hl) n

end TauCeti.Prism.Hom
