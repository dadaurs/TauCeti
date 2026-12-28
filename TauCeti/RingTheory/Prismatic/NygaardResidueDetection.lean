/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardResidueStep
public import TauCeti.RingTheory.Prismatic.NygaardFiniteGradeFaithfulSquare
public import TauCeti.RingTheory.Prismatic.NygaardGoodDetection

/-!
# Faithfully flat detection of the divided Frobenius image

The faithful flatness hypothesis belongs to the change of perfect
bases. Goodness, including the full image condition, may be tested
after transport to the closed spans, without prior identification of
the divided images on either side.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard TauCeti.DerivedDeRham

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

attribute [local instance] weightResidueAlgebra stepAlgebra

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "V" => twist φ (A ⧸ span (singleton (Orientation.gen δ)))
local notation "W" => twist ψ (B ⧸ span (singleton (Orientation.gen ε)))
local notation "hJ" => Submodule.FG.sup (Submodule.fg_span_singleton (p : B)) Q.fg_ideal

variable {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map i).gen}))}
  (a : i.ResidueGrades d C)

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "K" => (span (singleton (p : R)) ⊔ P₀.ideal)

variable (hk : IsCompletelyFaithfullyFlatModule R (span {(p : R)} ⊔ P₀.ideal)
    (viaRing k.toRingHom)) (hc : ∀ n, IsDerivedComplete (span {(p : A)} ⊔ P.ideal) (C n))

omit [HasDerivedCategory (ModuleCat A)] [HasDerivedCategory (ModuleCat B)] in
include hR a hc in
theorem ResidueGrades.hausdorff (n : ℕ) : IsHausdorff I (V ⧸ C n) := by
  obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
  refine (δ).isHausdorff_twist_quotient he _ (hc n) (k := 0) ?_
  simpa using isSMulRegular_iff_right_eq_zero_of_smul.mp (a.regular n)

include hR hS hs hP hQ a hk hc in
theorem good_iff_closedSteps (L : ℕ → Ideal A) (hle : ∀ n, L n ≤ fil φ P.ideal n)
    (hL : ∀ n, IsDerivedComplete I (L n)) :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    GoodForSteps (δ).isRegular L C ↔
      GoodForSteps (ε).isRegular (f.transportedIdeals δ L) (f.closedStep δ ∘ C) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (A ⧸ I))
  let := HasDerivedCategory.standard (ModuleCat.{u} (B ⧸ J))
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have hf := f.isCompletelyFaithfullyFlatModule_of_completeSquare δ hP hQ hs hk
  exact f.goodForSteps_iff_transport δ hf (f.comparisonOfResidueSteps hR hS hs d hP hQ a)
    hc (ResidueGrades.hausdorff hR d a hc) L hle hL

include hR hS hs hP hQ a hk hc in
theorem images_iff_closedSteps :
    (∀ n, (δ).dividedImage n = C n) ↔ ∀ n, (ε).dividedImage n = f.closedStep δ (C n) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (A ⧸ I))
  let := HasDerivedCategory.standard (ModuleCat.{u} (B ⧸ J))
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  have hf := f.isCompletelyFaithfullyFlatModule_of_completeSquare δ hP hQ hs hk
  exact f.all_grade_images_iff δ hf (f.comparisonOfResidueSteps hR hS hs d hP hQ a)
    hc (ResidueGrades.hausdorff hR d a hc)

end TauCeti.Prism.Hom
