/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGeneratedSteps
public import TauCeti.RingTheory.Prismatic.NygaardDividedImage

-- Compute the unit of the canonical Frobenius transport.
import all TauCeti.RingTheory.Prismatic.NygaardPrismBaseChange

/-!
# Completed Nygaard comparison from bounded divided cokernels

For a completely flat square over perfect prisms, assume the source
prism and the cokernels of its divided maps have bounded `p`-power
torsion. Then completed base change holds and the divided image is
computed modulo every power of the ideal of definition. The target
cokernel bound is needed only for the final closure assertion.
No proposed conjugate filtration or generation condition enters.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti.Prism.Orientation

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}
  (d : P.Orientation)

local notation "φ" => DeltaRing.frobenius p A

/-- The actual divided image in the twisted prism reduction. -/
abbrev dividedImage (n : ℕ) := (gradeToTwist φ d.isRegular n).hom.range

/-- A torsion condition on the cokernel, independent of any proposed
identification with a conjugate filtration. -/
@[expose] def BoundedCokernel (n : ℕ) : Prop :=
  ∃ k : ℕ, ∀ x : twist φ (A ⧸ span {d.gen}) ⧸ d.dividedImage n,
    (p : A) ^ (k + 1) • x = 0 → (p : A) ^ k • x = 0

theorem isDerivedComplete_dividedImage (n : ℕ) :
    IsDerivedComplete (span {(p : A)} ⊔ P.ideal) (d.dividedImage n) := by
  have hg := P.isDerivedComplete_nygaard_gr n
  rw [d.ideal_eq] at hg ⊢
  exact hg.of_linearEquiv (LinearEquiv.ofInjective (gradeToTwist φ d.isRegular n).hom
    (grDividedFrobenius_injective φ d.isRegular n))

end TauCeti.Prism.Orientation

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

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

variable (d : P₀.Orientation) (hP : P.IsBounded)
  (hf : IsCompletelyFlatModule A (span {(p : A)} ⊔ P.ideal)
    ((ModuleCat.restrictScalars f.toRingHom).obj (.of B B)))
  (ht : ∀ n, (d.map i).BoundedCokernel n)

local notation "δ" => d.map i
local notation "ε" => Orientation.map (d.map i) f
local notation "V" => twist φ (A ⧸ span (singleton (Orientation.gen δ)))
local notation "W" => twist ψ (B ⧸ span (singleton (Orientation.gen ε)))

include hR hP hf in
theorem isGE_dividedImage (n : ℕ) :
    ((transport f.completedExtension).obj (.of A ((δ).dividedImage n))).IsGE 0 := by
  obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
  obtain ⟨m, hm⟩ := (δ).bounded_twist_submodule ((δ).dividedImage n) hP
  exact isGE_transport_of_completelyFlat ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    f.toRingHom hf f.map_completionIdeal p
    (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))) e ((δ).le_sup_preimage he)
    (.of A ((δ).dividedImage n)) (fun x ↦ Subtype.ext ((δ).smul_twist_zero he x.val)) m hm

include hR hf ht in
theorem isGE_dividedCokernel (n : ℕ) :
    ((transport f.completedExtension).obj (.of A (V ⧸ (δ).dividedImage n))).IsGE 0 := by
  obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
  obtain ⟨m, hm⟩ := ht n
  exact isGE_transport_of_completelyFlat ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    f.toRingHom hf f.map_completionIdeal p
    (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))) e ((δ).le_sup_preimage he)
    (.of A (V ⧸ (δ).dividedImage n)) ((δ).smul_twist_quotient_zero he _) m hm

/-- Completed comparison under a torsion bound on the source divided cokernels. -/
def nygaardIsoOfBoundedCokernel (n : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal n)) :=
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  f.completedNygaardIso δ (δ).dividedImage (fun _ ↦ rfl)
    (f.isGE_dividedImage hR d hP hf) (f.isGE_dividedCokernel hR d hf ht) n

include hR hS hs hP hf ht in
private theorem eq_transport_of_bounded (n : ℕ) :
    have := f.isIso_homology_completedFrobenius_of_square hR hS hs
    transportIdeal f.completedExtension (f.nygaardTransport δ).unit
      (fil φ (span {(δ).gen}) n) = fil ψ (span {(ε).gen}) n := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  exact congrFun (transportIdeal_eq_fil (δ).isRegular (δ).dividedImage (fun _ ↦ rfl)
    (f.nygaardTransport δ) (ε).isRegular
    (f.isGE_dividedImage hR d hP hf) (f.isGE_dividedCokernel hR d hf ht)) n

include hR hS hs hP hf ht in
/-- The target divided image at every finite level is generated by the
ordinary images of the source divided values with twisted scalars. -/
theorem dividedImage_sup_pow_of_bounded (n m : ℕ) :
    (ε).dividedImage n ⊔ J ^ m • (⊤ : Submodule B W) =
      dividedImageSpan f.comp_frobenius (δ).isRegular n ⊔ J ^ m • (⊤ : Submodule B W) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  exact range_gradeToTwist_sup_pow f.comp_frobenius
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) Q.isDerivedComplete Q.le_comap_frobenius
    (δ).isRegular (ε).isRegular n (f.eq_transport_of_bounded hR hS hs d hP hf ht n) m

include hR hS hs hP hf ht in
/-- Under a target bound as well, the image is the adic closure of the
twisted span of the source divided values. -/
theorem dividedImage_closure_of_bounded (n : ℕ) (ht' : (ε).BoundedCokernel n) :
    (⨅ m : ℕ, dividedImageSpan f.comp_frobenius (δ).isRegular n ⊔
      J ^ m • (⊤ : Submodule B W)) = (ε).dividedImage n := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  refine iInf_dividedImageSpan_sup_pow f.comp_frobenius
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) Q.isDerivedComplete Q.le_comap_frobenius
    (δ).isRegular (ε).isRegular n (f.eq_transport_of_bounded hR hS hs d hP hf ht n) ?_
  obtain ⟨e, he⟩ := exists_frobenius_preimage hR d i
  have hu : ψ (f e) = (ε).gen := (f.map_frobenius e).symm.trans (congrArg f he)
  exact (ε).isHausdorff_twist_quotient hu _ ((ε).isDerivedComplete_dividedImage n)
    ht'.choose_spec

end TauCeti.Prism.Hom
