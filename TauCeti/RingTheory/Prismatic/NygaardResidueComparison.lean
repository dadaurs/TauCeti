/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletedComparison
public import TauCeti.RingTheory.Prismatic.NygaardGradeTransport
public import TauCeti.RingTheory.Prismatic.NygaardResidueSquare

-- Compare the two descriptions of the residue scalar action.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# Completed Nygaard comparison from the ordinary residue square

Start from the pushout of four residue rings, transversal prisms over
a pair of perfect prisms, and a good filtration on the source with flat
residue grades. The target steps are obtained by closed twisted span.
In particular no completed comparison or target image equality is an input.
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
  (hp : ResiduePushout h i.map_completionIdeal.le)
  (ht : P₀.IsTransversal) (hu : Q₀.IsTransversal)
  (d : P₀.Orientation) (hP : P.IsTransversal) (hQ : Q.IsTransversal)

attribute [local instance] weightResidueAlgebra stepAlgebra

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "K" => (span (singleton (p : R)) ⊔ P₀.ideal)

variable {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map i).gen}))}
  (a : i.ResidueGrades d C) {L : ℕ → Ideal A} (hl : GoodForSteps (d.map i).isRegular L C)

omit [HasDerivedCategory (ModuleCat A)] in
include a in
theorem ResidueGrades.flat_residue :
    Module.Flat (R ⧸ K) (viaRing
      (Ideal.quotientMap I i.toRingHom
        (Ideal.map_le_iff_le_comap.mp i.map_completionIdeal.le))) := by
  suffices ∀ (H : Ideal A) (h : Ideal.map i.toRingHom K ≤ H),
      H = span {(p : A)} ⊔ span {(δ).gen} →
        Module.Flat (R ⧸ K) (viaRing
          (Ideal.quotientMap H i.toRingHom (Ideal.map_le_iff_le_comap.mp h))) from
    this _ i.map_completionIdeal.le (by rw [(δ).ideal_eq])
  rintro _ _ rfl
  exact a.flat.1

omit [HasDerivedCategory (ModuleCat A)] [HasDerivedCategory (ModuleCat B)] in
include hp ht hu hP hQ a in
theorem completeSquare_of_grades : IsCompleteSquare I h :=
  f.isCompleteSquare_of_residue_pushout d ht hu hP hQ hp (ResidueGrades.flat_residue d a)

local notation "hs" => f.completeSquare_of_grades hp ht hu d hP hQ a

/-- A good filtration determines the comparison on the entire tower. -/
def comparisonOfResiduePushout : f.CompletedComparison :=
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  f.completedComparisonOfSteps δ (goodForSteps_iff.mp hl).2
    (f.stepComparisonOfGrades hR hS hs d hP hQ a hl)

include hR hS hp ht hu hP hQ a hl in
/-- The transported filtration has the divided Frobenius injection and
its prescribed closed image in every degree. -/
theorem good_of_residue_pushout :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    GoodForSteps (ε).isRegular (f.transportedIdeals δ L) (f.closedStep δ ∘ C) :=
  f.good_closedSteps hR hS hs d hP hQ a hl

end TauCeti.Prism.Hom
