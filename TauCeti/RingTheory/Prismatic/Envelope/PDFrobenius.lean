/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.DiagramFrobenius
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.DiagramFrobenius
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra

/-!
# Frobenius compatibility for maps into completed PD envelopes

The Frobenius lift on a completed PD envelope agrees with the Frobenius
of every delta structure extending the input. In particular, a diagram
comparison whose components are delta maps intertwines the two semilinear
Frobenius transformations.
-/

public section

open CategoryTheory

namespace TauCeti

open DeltaRing periodPDEnvelopeOfIdeal

universe u v

variable {p : ℕ} [Fact p.Prime]

namespace periodPDEnvelopeOfIdeal.Completion

variable {B : Type*} [CommRing B] [DeltaRing p B] [Algebra ℤ_[p] B] {J : Ideal B}

/-- Identify the completed PD Frobenius with the Frobenius of a compatible delta ring. -/
theorem frobeniusLift_eq_frobenius [DeltaRing p (Completion p J)]
    (h : IsDeltaMap p (algebraMap B (Completion p J))) :
    frobeniusLift p J (frobenius p B) (isFrobeniusLift_frobenius p B) =
      frobenius p (Completion p J) := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway
    (periodPDEnvelopeOfIdeal p J) p (isSMulRegular_natCast p J)
  intro x
  exact (frobeniusLift_algebraMap p J _ (isFrobeniusLift_frobenius p B) x).trans
    (h.map_frobenius x)

end periodPDEnvelopeOfIdeal.Completion

namespace Prism.EnvelopeDiagram

variable {A : Type u} [CommRing A] [DeltaRing p A]
  {C : Type*} [Category* C] {X Y : C ⥤ CommAlgCat.{v} A}
  [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]
  [∀ i, Algebra ℤ_[p] (Y.obj i)]
  (E : EnvelopeDiagram p X) (I : Completion.Relations Y)
  (hX : ∀ i, IsDeltaMap p (algebraMap A (X.obj i)))
  (hY : ∀ i, IsDeltaMap p (algebraMap A (Y.obj i)))
  (dY : ∀ ⦃i j⦄ (f : i ⟶ j), IsDeltaMap p (Y.map f).hom.toRingHom)
  [∀ i, DeltaRing p (Completion p (I.ideal i))]
  (hI : ∀ i, IsDeltaMap p (algebraMap (Y.obj i) (Completion p (I.ideal i))))

include hI in
/-- Compatibility of a delta comparison with semilinear Frobenius on the diagrams. -/
@[reassoc] theorem map_pdFrobenius (a : E.diagram ⟶ Completion.diagram p I)
    (ha : ∀ i, IsDeltaMap p (show E.diagram.obj i →+* Completion p (I.ideal i) from
      (a.app i).hom.toRingHom)) :
    a ≫ Completion.diagramFrobenius p I hY dY =
      E.semilinearFrobenius hX ≫
        Functor.whiskerRight a (CommAlgCat.restrictScalars (frobenius p A)) := by
  ext1
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  exact (RingHom.congr_fun (Completion.frobeniusLift_eq_frobenius (hI i))
    ((a.app i).hom x)).trans ((ha i).map_frobenius x).symm

end Prism.EnvelopeDiagram

end TauCeti
