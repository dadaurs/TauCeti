/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSeparatedDetection
public import TauCeti.RingTheory.Prismatic.NygaardDerivedComplete

/-!
# Detecting graded images without an initial image bound

Faithful flatness on the ordinary power quotients and separatedness of the
ambient quotient detect containment of the divided image. In the setting
of Bhatt–Scholze, Proposition 12.8 (4), this removes the prior image bound
from the grade comparison. The Tor bounds on transport of the actual
grades and the quotients by their images remain explicit.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v v' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]

/-- A faithfully flat map of ordinary reductions induced by a given ring map. -/
structure FaithfulReduction (f : A →+* B) (I : Ideal A) (J : Ideal B) where
  alg : Algebra (A ⧸ I) (B ⧸ J)
  flat : Module.FaithfullyFlat (A ⧸ I) (B ⧸ J)
  comm : (algebraMap (A ⧸ I) (B ⧸ J)).comp (Ideal.Quotient.mk I) =
    (Ideal.Quotient.mk J).comp f

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {I : Ideal A} {J : Ideal B} (hI : I.FG) (hJ : J.FG) (f : A →+* B)
  (hred : ∀ m : ℕ, FaithfulReduction f (I ^ m) (J ^ m))
  {φ : A →+* A} {ψ : B →+* B} {d : A} {b : B}
  (a : FrobeniusTransport (transportH0 (derivedCompletedBaseChange J hJ f)) φ ψ d b)
  (hd : IsRegular d) (hb : IsRegular b)
  (hgr : ∀ n, ((transport (derivedCompletedBaseChange J hJ f)).obj
    (.of A (gr φ (span {d}) n))).IsGE 0)
  (hq : ∀ n, ((transport (derivedCompletedBaseChange J hJ f)).obj
    (.of A (twist φ (A ⧸ span {d}) ⧸ (gradeToTwist φ hd n).hom.range))).IsGE 0)
  (i : ℕ) (C : Submodule A (twist φ (A ⧸ span {d})))
  (D : Submodule B (twist ψ (B ⧸ span {b}))) (e : StepComparison a hd C D)
  (hsep : IsHausdorff I (twist φ (A ⧸ span {d}) ⧸ C))

local notation "G" => transportH0 (derivedCompletedBaseChange J hJ f)

include hred hgr hq e hsep in
/-- The target image bound descends to any proposed step with separated
ambient quotient and compatible completed transport. -/
theorem range_gradeToTwist_le_of_target (ht : (gradeToTwist ψ hb i).hom.range ≤ D) :
    (gradeToTwist φ hd i).hom.range ≤ C := by
  let _ : ∀ m : ℕ, Algebra (A ⧸ I ^ m) (B ⧸ J ^ m) := fun m ↦ (hred m).alg
  let _ : ∀ m : ℕ, Module.FaithfullyFlat (A ⧸ I ^ m) (B ⧸ J ^ m) :=
    fun m ↦ (hred m).flat
  apply range_le_of_completed_range_le hJ f _ (fun m ↦ (hred m).comm) _ hsep
  have he := a.eq_fil hd hb hgr
    (injective_transport_grade hd (fun n ↦ (gradeToTwist φ hd n).hom.range) (fun _ ↦ rfl) hq)
  have hr := (range_of_eq hb he (a.le_fil hd) i).trans (a.range_grade hd hb hgr i)
  rintro _ ⟨x, rfl⟩
  have hx : a.modEquiv hd ((G).map (gradeToTwist φ hd i) x) ∈ (D : Set _) := by
    apply ht
    change _ ∈ Set.range (grDividedFrobenius ψ hb i)
    rw [hr]
    exact ⟨x, rfl⟩
  rw [← e.range] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, (a.modEquiv hd).injective hy⟩

variable [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ I))]
  [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ J))]

include hI hred hgr hq e hsep in
/-- Equality of a divided image with the proposed step can be tested
after completed extension, without assuming containment in either direction. -/
theorem range_gradeToTwist_iff_of_separated
    (hg : IsDerivedComplete I (gr φ (span {d}) i)) (hc : IsDerivedComplete I C) :
    (gradeToTwist φ hd i).hom.range = C ↔ (gradeToTwist ψ hb i).hom.range = D := by
  have red := hred 1
  rw [pow_one, pow_one] at red
  let _ := red.alg
  have := red.flat
  have he := range_gradeToTwist_iff_target hI hJ f red.comm a hd hb hgr hq i C D e hg hc
  exact ⟨fun h ↦ (he h.le).mp h, fun h ↦ (he
    (range_gradeToTwist_le_of_target hJ f hred a hd hb hgr hq i C D e hsep h.le)).mpr h⟩

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  [HasDerivedCategory.{v} (ModuleCat.{u} (A ⧸ (span {(p : A)} ⊔ P.ideal)))]
  [HasDerivedCategory.{v'} (ModuleCat.{u} (B ⧸ (span {(p : B)} ⊔ Q.ideal)))]
  (f : Hom P Q) (d : P.Orientation)
  [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]

local notation "I" => (span (singleton (p : A)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B

/-- Faithful detection of the graded image on prisms. Completeness
of the source grade follows from the prism axioms. -/
theorem grade_image_iff
    (hred : ∀ m : ℕ, FaithfulReduction f.toRingHom (I ^ m) (J ^ m))
    (hgr : ∀ n, ((transport f.completedExtension).obj
      (.of A (gr φ (span {d.gen}) n))).IsGE 0)
    (hq : ∀ n, ((transport f.completedExtension).obj
      (.of A (twist φ (A ⧸ span {d.gen}) ⧸
        (gradeToTwist φ d.isRegular n).hom.range))).IsGE 0)
    (i : ℕ) (C : Submodule A (twist φ (A ⧸ span {d.gen})))
    (D : Submodule B (twist ψ (B ⧸ span {(d.map f).gen})))
    (e : StepComparison (f.nygaardTransport d) d.isRegular C D)
    (hc : IsDerivedComplete I C) (hsep : IsHausdorff I (twist φ (A ⧸ span {d.gen}) ⧸ C)) :
    (gradeToTwist φ d.isRegular i).hom.range = C ↔
      (gradeToTwist ψ (d.map f).isRegular i).hom.range = D := by
  refine range_gradeToTwist_iff_of_separated ((Submodule.fg_span_singleton _).sup P.fg_ideal)
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) f.toRingHom hred (f.nygaardTransport d)
    d.isRegular (d.map f).isRegular hgr hq i C D e hsep ?_ hc
  rw [← d.ideal_eq]
  exact P.isDerivedComplete_nygaard_gr i

end TauCeti.Prism.Hom
