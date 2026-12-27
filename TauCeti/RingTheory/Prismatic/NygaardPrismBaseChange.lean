/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletedFrobenius
public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Completed Nygaard comparison for oriented prisms

For a map of prisms we complete at the actual target ideal `(p, J)`.
Rigidity transports the orientation and the prism axioms give the required
derived completeness. The remaining inputs are a comparison on H⁰ of
the canonical completed relative Frobenius, the source grade identification,
and lower bounds on completed transport of the steps and quotients of the
conjugate filtration. This isolates the prismatic base change inputs to
Bhatt–Scholze, Proposition 12.8 (3).
-/

public noncomputable section

open CategoryTheory DerivedCategory Ideal

universe w w' u

namespace TauCeti.Prism

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) (d : P.Orientation)

/-- Rigidity makes the image of an orientation an orientation. -/
@[expose, simps]
def Orientation.map (d : P.Orientation) (f : Hom P Q) : Q.Orientation where
  gen := f d.gen
  ideal_eq := by
    rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]
    rfl

/-- Frobenius is continuous for the ideal of prismatic completion. -/
theorem le_comap_frobenius (Q : Prism p B) :
    span {(p : B)} ⊔ Q.ideal ≤ (span {(p : B)} ⊔ Q.ideal).comap (DeltaRing.frobenius p B) :=
  Ideal.map_le_iff_le_comap.mp (((DeltaRing.isFrobeniusLift_frobenius p B).map_le_sup_span_natCast
    _).trans (sup_le le_rfl le_sup_left))

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

/-- Derived scalar extension completed at the target prism's ideal of definition. -/
abbrev Hom.completedExtension :=
  derivedCompletedBaseChange (span {(p : B)} ⊔ Q.ideal)
    ((Submodule.fg_span_singleton _).sup Q.fg_ideal) f.toRingHom

/-- The canonical relative Frobenius after derived prismatic completion. -/
abbrev Hom.completedFrobenius :=
  completedRelativeFrobenius f.comp_frobenius ((Submodule.fg_span_singleton _).sup Q.fg_ideal)
    Q.isDerivedComplete Q.le_comap_frobenius

variable [IsIso ((homologyFunctor (ModuleCat B) 0).map f.completedFrobenius)]

/-- Frobenius transport for the chosen prism generators. -/
def Hom.nygaardTransport :
    FrobeniusTransport (transportH0 f.completedExtension) (DeltaRing.frobenius p A)
      (DeltaRing.frobenius p B) d.gen (d.map f).gen :=
  canonicalFrobeniusTransport f.comp_frobenius _ Q.isDerivedComplete Q.le_comap_frobenius d.gen

variable (C : ℕ → Submodule A (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen})))
  (hC : ∀ i, (gradeToTwist (DeltaRing.frobenius p A) d.isRegular i).hom.range = C i)
  (hc : ∀ i, ((transport f.completedExtension).obj (.of A (C i))).IsGE 0)
  (hq : ∀ i, ((transport f.completedExtension).obj (.of A
    (twist (DeltaRing.frobenius p A) (A ⧸ span {d.gen}) ⧸ C i))).IsGE 0)

/-- The completed derived tensor of a Nygaard step is the target step in degree zero. -/
def Hom.completedNygaardIso (i : ℕ) :
    (transport f.completedExtension).obj (.of A (fil (DeltaRing.frobenius p A) P.ideal i)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (fil (DeltaRing.frobenius p B) Q.ideal i)) := by
  rw [d.ideal_eq, (d.map f).ideal_eq]
  exact completedFilIso d.isRegular C hC f.toRingHom _ _ (f.nygaardTransport d)
    (d.map f).isRegular hc hq Q.isDerivedComplete i

/-- The corresponding identification on grades. -/
def Hom.completedNygaardGrIso (i : ℕ) :
    (transport f.completedExtension).obj (.of A (gr (DeltaRing.frobenius p A) P.ideal i)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (gr (DeltaRing.frobenius p B) Q.ideal i)) := by
  rw [d.ideal_eq, (d.map f).ideal_eq]
  exact completedGrIso d.isRegular C hC f.toRingHom _ _ (f.nygaardTransport d)
    (d.map f).isRegular hc hq i

/-- The target grade is the completed transport of the conjugate step. -/
def Hom.completedConjugateStepIso (i : ℕ) :
    (transport f.completedExtension).obj (.of A (C i)) ≅
      (singleFunctor _ 0).obj (ModuleCat.of B (gr (DeltaRing.frobenius p B) Q.ideal i)) := by
  rw [(d.map f).ideal_eq]
  exact completedStepIso d.isRegular C hC f.toRingHom _ _ (f.nygaardTransport d)
    (d.map f).isRegular hc hq i

end TauCeti.Prism
