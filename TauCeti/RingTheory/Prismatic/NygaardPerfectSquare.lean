/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.SquareFrobenius
public import TauCeti.RingTheory.Prismatic.NygaardStepReduction
public import TauCeti.RingTheory.Prismatic.NygaardGoodDetection

-- Identify the ordinary twisted arrow with the linear map of the Frobenius square.
import all TauCeti.RingTheory.Prismatic.NygaardCompletedFrobenius

/-!
# Completed base change over a map of perfect prisms

In the square of prisms underlying Bhatt–Scholze, Proposition 12.8 (3),
a completed base change from perfect prisms implies the H⁰ relative
Frobenius comparison. This uses invertibility of Frobenius only on
the two base prisms. No ordinary flatness hypothesis is needed.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v v' u

namespace TauCeti.DeltaRing

variable {p : ℕ} {A : Type u} [CommRing A] {φ : A →+* A}

/-- An ideal containing `p` is contained in the radical of its image
under any Frobenius lift. -/
theorem IsFrobeniusLift.le_radical_map (hφ : IsFrobeniusLift p φ) {I : Ideal A}
    (hp : (p : A) ∈ I) : I ≤ (I.map φ).radical := by
  have hm : (p : A) ∈ I.map φ := by simpa only [map_natCast] using Ideal.mem_map_of_mem φ hp
  intro x hx
  refine ⟨p, ?_⟩
  have ht : φ x - x ^ p ∈ I.map φ :=
    Ideal.mem_of_dvd _ (hφ.dvd_sub_pow x) hm
  simpa only [sub_sub_cancel] using (I.map φ).sub_mem (Ideal.mem_map_of_mem φ hx) ht

end TauCeti.DeltaRing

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

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

include hR hS hs in
/-- The degree-zero relative Frobenius comparison follows from completed
base change along the perfect base square. -/
theorem isIso_homology_completedFrobenius_of_square :
    IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius) := by
  let σ := RingEquiv.ofBijective (DeltaRing.frobenius p S) hS.bijective
  have hi : I ≤ (Ideal.map φ I).radical :=
    (DeltaRing.isFrobeniusLift_frobenius p A).le_radical_map
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
  have hinv (r : R) : ∃ t, (φ) (i t) = i r ∧ σ (k t) = k r := by
    obtain ⟨t, rfl⟩ := hR.bijective.surjective r
    exact ⟨t, (i.map_frobenius t).symm, (k.map_frobenius t).symm⟩
  have hc := hs.frobenius hi f.comp_frobenius σ
    (fun s ↦ (j.map_frobenius s).symm) hinv f.map_completionIdeal.le
  have hg : IsCompleteExtension f.toRingHom J (twistMap f.comp_frobenius) := by
    have he : twistMap f.comp_frobenius = squareLinear f.comp_frobenius.symm := by ext; rfl
    rw [he]
    exact hc
  exact (isIso_homology_derivedCompletedLift_iff f.toRingHom
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    (isDerivedComplete_twist Q.isDerivedComplete Q.le_comap_frobenius)
    (twistMap f.comp_frobenius)).mpr hg

variable (d : P.Orientation)
  {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}))}
  {D : ℕ → Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {(d.map f).gen}))}
  (hD : ∀ n, IsDerivedComplete (span {(p : B)} ⊔ Q.ideal) (D n))
  (hle : ∀ (n : ℕ) (x : C n), twistQuotientMap f.comp_frobenius d.gen x.val ∈ D n)
  [HasDerivedCategory.{v} (ModuleCat.{u} (B ⧸ (span {(p : B)} ⊔ Q.ideal)))]
  (hr : ∀ n, IsIso ((derivedExtendScalars
    (Ideal.Quotient.mk (span {(p : B)} ⊔ Q.ideal))).map
      (scalarLift (stepMap f.comp_frobenius d.gen (C := C n) (D := D n) (hle n)))))

/-- Completed base change of Nygaard ideals for a square over perfect
prisms. The remaining comparison concerns only the given steps in the
twisted reductions, tested on the derived special fibre. -/
def nygaardIsoOfPerfectSquare
    (hc : ∀ n, (gradeToTwist φ d.isRegular n).hom.range = C n) (n : ℕ) :
    (transport f.completedExtension).obj (.of A (fil φ P.ideal n)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil ψ Q.ideal n)) :=
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  f.nygaardIsoOfReduction d hc hD hle hr n

include hR hS hs hD hr in
/-- The identified image on the target is the specified step itself. -/
theorem image_of_perfect_square
    (hc : ∀ n, (gradeToTwist φ d.isRegular n).hom.range = C n) (n : ℕ) :
    (gradeToTwist ψ (d.map f).isRegular n).hom.range = D n := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  exact f.image_of_step_comparison d hc (f.compareStepsOfReduction d hD hle hr) n

include hR hS hs hD hr in
/-- The canonical map becomes an isomorphism at every finite level. -/
theorem isIso_power_of_perfect_square
    (hc : ∀ n, (gradeToTwist φ d.isRegular n).hom.range = C n) (r n : ℕ)
    [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ J ^ r))] :
    IsIso ((derivedExtendScalars (Ideal.Quotient.mk (J ^ r))).map
      (derivedFilMap f.comp_frobenius f.map_ideal_le n)) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  exact f.isIso_power_of_step_reduction d hc hD hle hr r n

include hR hS hs hD hr in
/-- Compatibility with the derived inverse limits for the two parameters. -/
theorem isIso_limit_of_perfect_square
    (hc : ∀ n, (gradeToTwist φ d.isRegular n).hom.range = C n)
    [HasDerivedCategory.{v'} (ModuleTower.{u} B)] (n : ℕ) :
    IsIso ((powerQuotientLimit (p : B) ⋙ powerQuotientLimit (d.map f).gen).map
      (derivedFilMap f.comp_frobenius f.map_ideal_le n)) := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  exact f.isIso_limit_of_step_reduction d hc hD hle hr n

open TauCeti.DerivedDeRham

include hR hS hs hD hr in
/-- Detection on a completely faithfully flat square with separated
quotients by the proposed steps. -/
theorem images_iff_of_perfect_square
    [HasDerivedCategory.{v'} (ModuleCat.{u} (A ⧸ I))]
    (hf : IsCompletelyFaithfullyFlatModule A I
      ((ModuleCat.restrictScalars f.toRingHom).obj (.of B B)))
    (hc : ∀ n, IsDerivedComplete I (C n))
    (hsep : ∀ n, IsHausdorff I (twist φ (A ⧸ span {d.gen}) ⧸ C n)) :
    (∀ n, (gradeToTwist φ d.isRegular n).hom.range = C n) ↔
      ∀ n, (gradeToTwist ψ (d.map f).isRegular n).hom.range = D n := by
  have := f.isIso_homology_completedFrobenius_of_square hR hS hs
  exact f.all_grade_images_iff d hf (f.compareStepsOfReduction d hD hle hr) hc hsep

end TauCeti.Prism.Hom
