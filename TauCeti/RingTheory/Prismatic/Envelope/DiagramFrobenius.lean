/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.DiagramExistence
public import TauCeti.RingTheory.Prismatic.Envelope.DiagramLift
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Semilinear Frobenius for diagrams of envelopes

Frobenius is semilinear over the Frobenius of the base. We prove
compatibility with the units, with changes of presentation and with
universal lifts to other diagrams of prisms. This construction does not
require the ideals defining the envelopes to be Frobenius-stable.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {C : Type*} [Category* C] {X Y : C ⥤ CommAlgCat.{v} A}
  [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]

namespace DeltaRing

local notation "U" => CommAlgCat.restrictScalars (frobenius p A)

variable (hX : ∀ i, IsDeltaMap p (algebraMap A (X.obj i)))
  (dX : ∀ ⦃i j⦄ (f : i ⟶ j), IsDeltaMap p (X.map f).hom.toRingHom)
  (hY : ∀ i, IsDeltaMap p (algebraMap A (Y.obj i)))
  (dY : ∀ ⦃i j⦄ (f : i ⟶ j), IsDeltaMap p (Y.map f).hom.toRingHom)

/-- Bundle a ring map with a prescribed commutativity equation over the base. -/
@[expose] def algMapOver {R T : CommAlgCat.{v} A} (f : R →+* T)
    (h : ∀ a, f (algebraMap A R a) = algebraMap A T a) : R ⟶ T :=
  CommAlgCat.ofHom { toRingHom := f, commutes' := h }

/-- Frobenius on a diagram of delta algebras. -/
@[expose, simps] def diagramFrobenius : X ⟶ X ⋙ (U) where
  app i := algMapOver (frobenius p (X.obj i))
    fun a ↦ ((hX i).map_frobenius a).symm
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ((dX f).map_frobenius x).symm

/-- Maps of diagrams of delta algebras commute with semilinear Frobenius. -/
@[reassoc] theorem diagramFrobenius_naturality (a : X ⟶ Y)
    (ha : ∀ i, IsDeltaMap p (a.app i).hom.toRingHom) :
    a ≫ diagramFrobenius hY dY =
      diagramFrobenius hX dX ≫ Functor.whiskerRight a (U) := by
  ext1
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  exact ((ha i).map_frobenius x).symm

end DeltaRing

namespace Prism.EnvelopeDiagram

open DeltaRing

local notation "U" => CommAlgCat.restrictScalars (frobenius p A)

variable (E : EnvelopeDiagram p X) (F : EnvelopeDiagram p Y)
  (hX : ∀ i, IsDeltaMap p (algebraMap A (X.obj i)))
  (hY : ∀ i, IsDeltaMap p (algebraMap A (Y.obj i)))


/-- Termwise Frobenius on the chosen prismatic envelopes. -/
@[expose] def semilinearFrobenius : E.diagram ⟶ E.diagram ⋙ (U) :=
  diagramFrobenius (X := E.diagram) (fun i ↦ (E.term i).isDeltaMap_base (hX i))
    (fun i j f ↦ (E.term i).isDeltaMap_map (E.term j) (X.map f) (E.delta f) (E.stable f))

@[reassoc] theorem unit_semilinearFrobenius :
    E.unit ≫ E.semilinearFrobenius hX =
      diagramFrobenius hX (fun _ _ f ↦ E.delta f) ≫ Functor.whiskerRight E.unit (U) :=
  diagramFrobenius_naturality _ _ _ _ _ fun i ↦ (E.term i).isEnvelope.isDeltaMap

variable (a : X ⟶ Y) (ha : ∀ i, IsDeltaMap p (a.app i).hom.toRingHom)

@[reassoc] theorem map_semilinearFrobenius
    (hi : ∀ i, (E.ideal i).map (a.app i).hom.toRingHom ≤ F.ideal i) :
    E.map F a ha hi ≫ F.semilinearFrobenius hY =
      E.semilinearFrobenius hX ≫ Functor.whiskerRight (E.map F a ha hi) (U) :=
  diagramFrobenius_naturality _ _ _ _ _ fun i ↦
    (E.term i).isDeltaMap_map (F.term i) (a.app i) (ha i) (hi i)

@[reassoc] theorem lift_semilinearFrobenius (Q : ∀ i, Prism p (Y.obj i))
    (dY : ∀ ⦃i j⦄ (f : i ⟶ j), IsDeltaMap p (Y.map f).hom.toRingHom)
    (hi : ∀ i, (E.ideal i).map (a.app i).hom.toRingHom ≤ (Q i).ideal) :
    E.lift Q dY a ha hi ≫ diagramFrobenius hY dY =
      E.semilinearFrobenius hX ≫ Functor.whiskerRight (E.lift Q dY a ha hi) (U) :=
  diagramFrobenius_naturality _ _ _ _ _ fun i ↦
    (E.term i).isDeltaMap_lift (Q i) (a.app i) (ha i) (hi i)

end Prism.EnvelopeDiagram

end TauCeti
