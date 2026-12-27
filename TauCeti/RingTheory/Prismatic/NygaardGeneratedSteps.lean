/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardBoundedStep
public import TauCeti.RingTheory.Prismatic.NygaardPerfectSquare

/-!
# Completed Nygaard base change and detection from generators

For a completely flat square over a perfect base, we give an elementary
criterion on the proposed conjugate steps in the twisted reductions.
We need bounded torsion of the ambient quotients on the source and
generation modulo `p` on the target. Complete faithful flatness enters
only for the reverse implication. No higher Tor vanishing or comparison
maps for the steps are part of the hypotheses.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal
open scoped Pointwise

universe w w' v v' u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard TauCeti.DerivedDeRham

section Steps

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) (d : P.Orientation)

local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

/-- Conditions on the submodules of the twisted reductions, independent
of the Nygaard images. -/
structure GeneratedSteps
    (C : ℕ → Submodule A (twist φ (A ⧸ span {d.gen})))
    (D : ℕ → Submodule B (twist ψ (B ⧸ span {(d.map f).gen}))) : Prop where
  complete : ∀ n, IsDerivedComplete (span {(p : B)} ⊔ Q.ideal) (D n)
  maps : ∀ (n : ℕ) (x : C n), twistQuotientMap f.comp_frobenius d.gen x.val ∈ D n
  span_mod : ∀ n, (⊤ : Submodule B (D n)) ≤ Submodule.span B (Set.range (fun x : C n ↦
    (show D n from stepMap f.comp_frobenius d.gen (C := C n) (D := D n) (maps n) x))) ⊔
      (p : B) • (⊤ : Submodule B (D n))
  bounded : ∀ n, ∃ k : ℕ, ∀ x : twist φ (A ⧸ span {d.gen}) ⧸ C n,
    (p : A) ^ (k + 1) • x = 0 → (p : A) ^ k • x = 0

end Steps

variable {p : ℕ} [Fact p.Prime] {R S A B : Type u}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [DeltaRing p R] [DeltaRing p S] [DeltaRing p A] [DeltaRing p B]
  {P₀ : Prism p R} {Q₀ : Prism p S} {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) {i : Hom P₀ P} {j : Hom Q₀ Q} {k : Hom P₀ Q₀}
  (hR : DeltaRing.IsPerfect p R) (hS : DeltaRing.IsPerfect p S)
  {h : f.toRingHom.comp i.toRingHom = j.toRingHom.comp k.toRingHom}
  (hs : IsCompleteSquare (span {(p : A)} ⊔ P.ideal) h)

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

variable (d : P₀.Orientation)
  {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {(d.map i).gen}))}
  {D : ℕ → Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {((d.map i).map f).gen}))}
  (hP : P.IsBounded) (hg : GeneratedSteps f (d.map i) C D)
  (hf : IsCompletelyFlatModule A (span {(p : A)} ⊔ P.ideal)
    ((ModuleCat.restrictScalars f.toRingHom).obj (.of B B)))

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f

omit [HasDerivedCategory (ModuleCat A)] [HasDerivedCategory (ModuleCat B)] in
include hR in
theorem exists_frobenius_preimage (i : Hom P₀ P) :
    ∃ e, φ e = (d.map i).gen := by
  obtain ⟨x, hx⟩ := hR.bijective.surjective d.gen
  exact ⟨i x, (i.map_frobenius x).symm.trans (congrArg i hx)⟩

/-- The compatible derived comparison is a consequence of the generators. -/
def compareGeneratedSteps [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]
    (n : ℕ) : StepComparison (f.nygaardTransport δ) (δ).isRegular (C n) (D n) :=
  f.compareBoundedStep δ hP hf (exists_frobenius_preimage hR d i).choose_spec
    (hg.complete n) (hg.maps n) (hg.span_mod n) (hg.bounded n).choose_spec

/-- Forward comparison of the actual derived completed tensor of each
Nygaard ideal with the corresponding ideal of the target. -/
def nygaardIsoOfGenerators (hc : ∀ n, (gradeToTwist φ (δ).isRegular n).hom.range = C n)
    (n : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal n)) :=
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  f.nygaardStepIso δ hc (f.compareGeneratedSteps hR d hP hg hf) n

include hR hS hs hP hg hf in
/-- The target image computation with only the ordinary generator criterion. -/
theorem image_of_generators (hc : ∀ n, (gradeToTwist φ (δ).isRegular n).hom.range = C n)
    (n : ℕ) : (gradeToTwist ψ (ε).isRegular n).hom.range = D n := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  exact f.image_of_step_comparison δ hc (f.compareGeneratedSteps hR d hP hg hf) n

include hR hS hs hP hg in
/-- Detect the complete image calculation on a completely faithfully flat square. -/
theorem images_iff_of_generators
    [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ I))]
    [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ J))]
    (hff : IsCompletelyFaithfullyFlatModule A I
      ((ModuleCat.restrictScalars f.toRingHom).obj (.of B B)))
    (hc : ∀ n, IsDerivedComplete I (C n)) :
    (∀ n, (gradeToTwist φ (δ).isRegular n).hom.range = C n) ↔
      ∀ n, (gradeToTwist ψ (ε).isRegular n).hom.range = D n := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  apply f.all_grade_images_iff δ hff
    (f.compareGeneratedSteps hR d hP hg hff.isCompletelyFlatModule) hc
  intro n
  obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
  exact (δ).isHausdorff_twist_quotient he (C n) (hc n) (hg.bounded n).choose_spec

end TauCeti.Prism.Hom
