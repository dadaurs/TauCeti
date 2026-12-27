/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Diagram

/-!
# Semilinear Frobenius on completed PD envelope diagrams

Frobenius on a delta algebra extends to its completed PD envelope even if
the ideal itself is not preserved. On a diagram of delta algebras over a
delta ring, these maps form a transformation over the Frobenius of the
base, compatible with maps of presentations.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

open DeltaRing

universe u v

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {B D : CommAlgCat.{v} A} [DeltaRing p B] [DeltaRing p D]
  [Algebra ℤ_[p] B] [Algebra ℤ_[p] D]

local notation "U" => CommAlgCat.restrictScalars (frobenius p A)

/-- Bundle a ring map retaining the algebra structures of its specified endpoints. -/
@[expose] def overMap {S T : CommAlgCat.{v} A} (f : S →+* T)
    (h : ∀ a, f (algebraMap A S a) = algebraMap A T a) : S ⟶ T :=
  CommAlgCat.ofHom { toRingHom := f, commutes' := h }

/-- Completed Frobenius as a morphism over the Frobenius of the base. -/
@[expose] def semilinearFrobenius (I : Ideal B) (h : IsDeltaMap p (algebraMap A B)) :
    relative p I ⟶ (U).obj (relative p I) :=
  overMap (frobeniusLift p I (frobenius p B) (isFrobeniusLift_frobenius p B)) fun a ↦
      (frobeniusLift_algebraMap p I (frobenius p B) (isFrobeniusLift_frobenius p B)
        (algebraMap A B a)).trans
        (congrArg (algebraMap B (Completion p I)) (h.map_frobenius a).symm)

theorem semilinearFrobenius_algebraMap (I : Ideal B)
    (h : IsDeltaMap p (algebraMap A B)) (b : B) :
    (semilinearFrobenius p I h).hom (algebraMap B (Completion p I) b) =
      algebraMap B (Completion p I) (frobenius p B b) :=
  frobeniusLift_algebraMap p I _ (isFrobeniusLift_frobenius p B) b

theorem semilinearFrobenius_naturality {I : Ideal B} {J : Ideal D}
    (hB : IsDeltaMap p (algebraMap A B)) (hD : IsDeltaMap p (algebraMap A D))
    (f : B ⟶ D) (hf : IsDeltaMap p f.hom.toRingHom) (hi : I.map f.hom.toRingHom ≤ J) :
    relativeMap p f hi ≫ semilinearFrobenius p J hD =
      semilinearFrobenius p I hB ≫ (U).map (relativeMap p f hi) := by
  apply ConcreteCategory.hom_ext
  intro x
  exact frobeniusLift_map p I _ (isFrobeniusLift_frobenius p B)
    _ (isFrobeniusLift_frobenius p D) f.hom.toRingHom
    (Ideal.map_le_iff_le_comap.mp hi) hf.comp_frobenius.symm x

variable {C : Type*} [Category* C] {X Y : C ⥤ CommAlgCat.{v} A}
  [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]
  [∀ i, Algebra ℤ_[p] (X.obj i)] [∀ i, Algebra ℤ_[p] (Y.obj i)]
  (I : Relations X) (hX : ∀ i, IsDeltaMap p (algebraMap A (X.obj i)))
  (dX : ∀ ⦃i j⦄ (f : i ⟶ j), IsDeltaMap p (X.map f).hom.toRingHom)

/-- The semilinear Frobenius of a diagram of completed PD envelopes. -/
@[expose, simps] def diagramFrobenius : diagram p I ⟶ diagram p I ⋙ (U) where
  app i := semilinearFrobenius p (I.ideal i) (hX i)
  naturality i j f :=
    semilinearFrobenius_naturality p (hX i) (hX j) (X.map f) (dX f) (I.stable f)

variable (J : Relations Y) (hY : ∀ i, IsDeltaMap p (algebraMap A (Y.obj i)))
  (dY : ∀ ⦃i j⦄ (f : i ⟶ j), IsDeltaMap p (Y.map f).hom.toRingHom)

/-- Compatibility of the semilinear Frobenius with a map of presentations. -/
@[reassoc] theorem diagramFrobenius_naturality (a : X ⟶ Y)
    (ha : ∀ i, IsDeltaMap p (a.app i).hom.toRingHom)
    (hi : ∀ i, (I.ideal i).map (a.app i).hom.toRingHom ≤ J.ideal i) :
    diagramMap p I J a hi ≫ diagramFrobenius p J hY dY =
      diagramFrobenius p I hX dX ≫ Functor.whiskerRight (diagramMap p I J a hi) (U) := by
  ext1
  funext i
  exact semilinearFrobenius_naturality p (hX i) (hY i) (a.app i) (ha i) (hi i)

end TauCeti.periodPDEnvelopeOfIdeal.Completion
