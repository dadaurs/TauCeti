/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFiniteGradePrism

/-!
# The canonical comparison of the entire completed Nygaard filtration

Keep the ideals, associated grades and tower of quotients together,
including naturality and factorization of the actual derived maps.
The comparison is determined by the ring map independently of choices
of bases, orientations and descriptions of the conjugate steps.
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' v u

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q)

local notation "J" => (span (singleton (p : B)) ⊔ Q.ideal)
local notation "hJ" => Submodule.FG.sup (Submodule.fg_span_singleton (p : B)) Q.fg_ideal
local notation "φ" => DeltaRing.frobenius p A
local notation "ψ" => DeltaRing.frobenius p B
local notation "T" => f.completedExtension
local notation "M" => fil φ P.ideal
local notation "N" => fil ψ Q.ideal
local notation "S" => singleFunctor (ModuleCat B) 0
local notation "U" => derivedCompletedBaseChangeUnitIso J hJ f.toRingHom Q.isDerivedComplete
local notation "η" => derivedCompletionUnit J hJ

/-- An isomorphism of filtrations with its induced isomorphisms on
grades and quotients, all extending the canonical scalar lifts. -/
@[ext] structure CompletedComparison where
  ideal (n : ℕ) :
    (transport T).obj (.of A (M n)) ≅ (S).obj (.of B (N n))
  grade (n : ℕ) :
    (transport T).obj (.of A (gr φ P.ideal n)) ≅ (S).obj (ModuleCat.of B (gr ψ Q.ideal n))
  quotient (n : ℕ) :
    (transport T).obj (.of A (A ⧸ M n)) ≅ (S).obj (ModuleCat.of B (B ⧸ N n))
  subtype (n : ℕ) :
    (ideal n).hom ≫ (S).map (ModuleCat.ofHom (N n).subtype) =
      (transport T).map (ModuleCat.ofHom (M n).subtype) ≫ (U).hom
  inclusion {m n : ℕ} (h : m ≤ n) :
    (transport T).map (ModuleCat.ofHom (Submodule.inclusion
      (show M n ≤ M m from fil_antitone h))) ≫ (ideal m).hom =
      (ideal n).hom ≫ (S).map (ModuleCat.ofHom (Submodule.inclusion
        (show N n ≤ N m from fil_antitone h)))
  mkQ (n : ℕ) :
    (transport T).map (ModuleCat.ofHom (M n).mkQ) ≫ (quotient n).hom =
      (U).hom ≫ (S).map (ModuleCat.ofHom (N n).mkQ)
  transition {m n : ℕ} (hmn : m ≤ n) :
    (transport T).map (ModuleCat.ofHom (Submodule.factor
        (show M n ≤ M m from fil_antitone hmn))) ≫ (quotient m).hom =
      (quotient n).hom ≫ (S).map (ModuleCat.ofHom (Submodule.factor
        (show N n ≤ N m from fil_antitone hmn)))
  projection (n : ℕ) :
    (transport T).map (grProj φ P.ideal n) ≫ (grade n).hom =
      (ideal n).hom ≫ (S).map (grProj ψ Q.ideal n)
  gradedInclusion (n : ℕ) :
    (transport T).map (grToFilQuotient φ P.ideal n) ≫ (quotient (n + 1)).hom =
      (grade n).hom ≫ (S).map (grToFilQuotient ψ Q.ideal n)
  filMap_eq (n : ℕ) :
    derivedFilMap f.comp_frobenius f.map_ideal_le n =
      (derivedCompletionUnit J ((Submodule.fg_span_singleton _).sup Q.fg_ideal)).app _ ≫
        (ideal n).hom
  grMap_eq (n : ℕ) :
    derivedGrMap f.comp_frobenius f.map_ideal_le n = (η).app _ ≫ (grade n).hom
  quotientMap_eq (n : ℕ) :
    derivedFilQuotientMap f.comp_frobenius f.map_ideal_le n = (η).app _ ≫ (quotient n).hom

private theorem iso_ext {X Y : DerivedCategory (ModuleCat.{u} B)}
    (a b : (derivedCompletion J hJ).obj X ≅ Y)
    (h : (η).app X ≫ a.hom = (η).app X ≫ b.hom) : a = b := by
  have ht := (derivedComplete J).prop_of_iso a (derivedComplete_derivedCompletion_obj _ _ _)
  exact Iso.ext ((ht.bijective_derivedCompletionUnit_app_comp hJ X).injective h)

/-- The canonical maps determine the comparison, even for different
systems of conjugate steps. -/
instance : Subsingleton f.CompletedComparison where
  allEq a b := by
    apply CompletedComparison.ext
    · exact funext fun n ↦ iso_ext (Q := Q) _ _ ((a.filMap_eq n).symm.trans (b.filMap_eq n))
    · exact funext fun n ↦ iso_ext (Q := Q) _ _ ((a.grMap_eq n).symm.trans (b.grMap_eq n))
    · exact funext fun n ↦ iso_ext (Q := Q) _ _
        ((a.quotientMap_eq n).symm.trans (b.quotientMap_eq n))

variable (d : P.Orientation)
  [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]
  {C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}))}
  {D : ℕ → Submodule B (twist (DeltaRing.frobenius p B) (B ⧸ span {(d.map f).gen}))}
  (hc : ∀ i, (gradeToTwist (DeltaRing.frobenius p A) d.isRegular i).hom.range = C i)
  (e : ∀ i, StepComparison (f.nygaardTransport d) d.isRegular (C i) (D i))

/-- A construction from the source image identification and compatible
derived completed comparisons of the filtration steps. -/
def completedComparisonOfSteps : f.CompletedComparison where
  ideal := f.nygaardStepIso d hc e
  grade := f.nygaardGradeIsoOfSteps d hc e
  quotient := f.nygaardQuotientIsoOfSteps d hc e
  subtype := f.nygaardStepIso_subtype d hc e
  inclusion := f.nygaardStepIso_naturality d hc e
  mkQ := f.nygaardQuotientIsoOfSteps_mkQ d hc e
  transition := f.nygaardQuotientIsoOfSteps_naturality d hc e
  projection := f.nygaardGradeIsoOfSteps_proj d hc e
  gradedInclusion := f.nygaardQuotientIsoOfSteps_grade d hc e
  filMap_eq := f.derivedFilMap_eq_of_steps d hc e
  grMap_eq := f.derivedGrMap_eq_of_steps d hc e
  quotientMap_eq := f.derivedFilQuotientMap_eq_of_steps d hc e

end TauCeti.Prism.Hom
