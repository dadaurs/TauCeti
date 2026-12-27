/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.DiagramIso

/-!
# Existence of envelope diagrams over an oriented prism

When each relation ideal contains the image of the base prism ideal,
a single orientation supplies the distinguished element in every degree.
The resulting diagram of prismatic envelopes is independent of the
orientation up to a canonical isomorphism compatible with the unit maps.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Prism

open DeltaRing

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]

namespace RelativeEnvelope

variable {B : CommAlgCat.{v} A} [DeltaRing p B] {J : Ideal B}

/-- The general prismatic envelope of a pair with a distinguished element,
equipped with the induced algebra structure over the base. -/
@[expose] def ofDistinguished {d : B} (hd : IsDistinguished p d) (h : d ∈ J) :
    RelativeEnvelope p B J := by
  letI := ((algebraMap B (Envelope p d J)).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B (Envelope p d J) := .of_algebraMap_eq' rfl
  exact {
    mem_sup := hd.natCast_mem_sup_map_frobenius h
    obj := CommAlgCat.of A (Envelope p d J)
    prism := envelope hd J
    isEnvelope := isEnvelope_envelope hd h }

variable [DeltaRing p A] {P : Prism p A} (E : RelativeEnvelope p B J)
  (hB : IsDeltaMap p (algebraMap A B)) (hJ : P.ideal.map (algebraMap A B) ≤ J)

include hB in
theorem isDeltaMap_base : IsDeltaMap p (algebraMap A E.obj) := by
  rw [IsScalarTower.algebraMap_eq A B E.obj]
  exact E.isEnvelope.isDeltaMap.comp hB

include hB hJ in
/-- The prism ideal on each envelope is the extension of the base ideal. -/
theorem base_ideal : P.ideal.map (algebraMap A E.obj) = E.prism.ideal := by
  apply P.map_ideal_eq E.prism (E.isDeltaMap_base hB)
  rw [IsScalarTower.algebraMap_eq A B E.obj, ← Ideal.map_map]
  exact (Ideal.map_mono hJ).trans E.isEnvelope.map_le

end RelativeEnvelope

namespace EnvelopeDiagram

variable [DeltaRing p A] {P : Prism p A} {C : Type*} [Category* C]
  {X : C ⥤ CommAlgCat.{v} A} [∀ i, DeltaRing p (X.obj i)]
  (d : P.Orientation) (J : ∀ i, Ideal (X.obj i))
  (hX : ∀ i, IsDeltaMap p (algebraMap A (X.obj i)))
  (hJ : ∀ i, P.ideal.map (algebraMap A (X.obj i)) ≤ J i)
  (hδ : ∀ ⦃i j⦄ (f : i ⟶ j), IsDeltaMap p (X.map f).hom.toRingHom)
  (hs : ∀ ⦃i j⦄ (f : i ⟶ j), (J i).map (X.map f).hom.toRingHom ≤ J j)

/-- A choice of orientation produces an actual diagram of envelopes from
any compatible family of ideals containing the base prism ideal. -/
@[expose] def ofOrientation : EnvelopeDiagram p X where
  ideal := J
  delta f := hδ f
  stable f := hs f
  term i := RelativeEnvelope.ofDistinguished (d.isDistinguished.map (hX i))
    (hJ i (Ideal.mem_map_of_mem _ d.gen_mem))

/-- The canonical comparison between two choices of base orientation. -/
@[expose] def orientationIso (e : P.Orientation) :
    (ofOrientation d J hX hJ hδ hs).diagram ≅ (ofOrientation e J hX hJ hδ hs).diagram :=
  choiceIso _ _ fun _ ↦ rfl

@[reassoc] theorem unit_orientationIso (e : P.Orientation) :
    (ofOrientation d J hX hJ hδ hs).unit ≫ (orientationIso d J hX hJ hδ hs e).hom =
      (ofOrientation e J hX hJ hδ hs).unit :=
  unit_choiceIso _ _ _

theorem orientationIso_trans (e f : P.Orientation) :
    orientationIso d J hX hJ hδ hs e ≪≫ orientationIso e J hX hJ hδ hs f =
      orientationIso d J hX hJ hδ hs f :=
  choiceIso_trans _ _ _ _ _

end EnvelopeDiagram

end TauCeti.Prism
