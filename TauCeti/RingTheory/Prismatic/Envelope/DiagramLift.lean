/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.Diagram

/-!
# The universal property of a diagram of prismatic envelopes

A compatible family of delta maps carrying the relations into the target
prism ideals extends uniquely to the diagram of envelopes. Naturality of
the extensions follows from uniqueness on each source term. It suffices
that the target transition maps respect delta.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Prism

open DeltaRing

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]

namespace RelativeEnvelope

variable {B D : CommAlgCat.{v} A} [DeltaRing p B] [DeltaRing p D]
  {I : Ideal B} (E : RelativeEnvelope p B I) (Q : Prism p D)
  (a : B ⟶ D) (ha : IsDeltaMap p a.hom.toRingHom) (hi : I.map a.hom.toRingHom ≤ Q.ideal)

/-- Extension of a map into a prism, as a morphism over the base. -/
@[expose] def lift : E.obj ⟶ D :=
  CommAlgCat.ofHom {
    toRingHom := (E.isEnvelope.lift E.mem_sup a.hom.toRingHom ha hi).toRingHom
    commutes' := fun r ↦ by
      rw [IsScalarTower.algebraMap_apply A B E.obj]
      exact (E.isEnvelope.lift_algebraMap E.mem_sup a.hom.toRingHom ha hi _).trans
        (a.hom.commutes r) }

theorem isDeltaMap_lift : IsDeltaMap p (E.lift Q a ha hi).hom.toRingHom :=
  (E.isEnvelope.lift E.mem_sup a.hom.toRingHom ha hi).isDeltaMap

theorem lift_ideal_eq :
    E.prism.ideal.map (E.lift Q a ha hi).hom.toRingHom = Q.ideal :=
  (E.isEnvelope.lift E.mem_sup a.hom.toRingHom ha hi).map_ideal_eq

@[reassoc] theorem unit_lift : E.unit ≫ E.lift Q a ha hi = a := by
  ext x
  exact E.isEnvelope.lift_algebraMap E.mem_sup a.hom.toRingHom ha hi x

include hi ha in
/-- Two delta maps extending the same map into a prism agree. -/
theorem lift_ext {f g : E.obj ⟶ D} (hf : IsDeltaMap p f.hom.toRingHom)
    (hg : IsDeltaMap p g.hom.toRingHom) (he : E.unit ≫ f = a) (he' : E.unit ≫ g = a) :
    f = g := by
  apply CommAlgCat.hom_ext
  apply AlgHom.toRingHom_injective
  exact (E.isEnvelope.existsUnique Q ha hi).unique
    ⟨hf, congrArg (fun b ↦ b.hom.toRingHom) he⟩
    ⟨hg, congrArg (fun b ↦ b.hom.toRingHom) he'⟩

end RelativeEnvelope

namespace EnvelopeDiagram

variable {C : Type*} [Category* C] {X Y : C ⥤ CommAlgCat.{v} A}
  [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]
  (E : EnvelopeDiagram p X) (Q : ∀ i, Prism p (Y.obj i))
  (dY : ∀ ⦃i j⦄ (f : i ⟶ j), IsDeltaMap p (Y.map f).hom.toRingHom)
  (a : X ⟶ Y) (ha : ∀ i, IsDeltaMap p (a.app i).hom.toRingHom)
  (hi : ∀ i, (E.ideal i).map (a.app i).hom.toRingHom ≤ (Q i).ideal)

/-- Universal extension to the envelope diagram. -/
@[expose, simps] def lift : E.diagram ⟶ Y where
  app i := (E.term i).lift (Q i) (a.app i) (ha i) (hi i)
  naturality i j f := by
    have hd : IsDeltaMap p (X.map f ≫ a.app j).hom.toRingHom := (ha j).comp (E.delta f)
    have hh : (E.ideal i).map (X.map f ≫ a.app j).hom.toRingHom ≤ (Q j).ideal := by
      change (E.ideal i).map ((a.app j).hom.toRingHom.comp (X.map f).hom.toRingHom) ≤ _
      rw [← Ideal.map_map]
      exact (Ideal.map_mono (E.stable f)).trans (hi j)
    refine (E.term i).lift_ext (Q j) _ hd hh
      (((E.term j).isDeltaMap_lift _ _ _ _).comp
        ((E.term i).isDeltaMap_map (E.term j) (X.map f) (E.delta f) (E.stable f)))
      ((dY f).comp ((E.term i).isDeltaMap_lift _ _ _ _)) ?_ ?_
    · erw [diagram_map, RelativeEnvelope.unit_map_assoc, RelativeEnvelope.unit_lift]
    · erw [RelativeEnvelope.unit_lift_assoc, a.naturality]

@[reassoc] theorem unit_lift : E.unit ≫ E.lift Q dY a ha hi = a := by
  ext1
  funext i
  exact (E.term i).unit_lift _ _ _ _

/-- The chosen delta structure on each term of the resulting diagram. -/
instance diagramDelta (i : C) : DeltaRing p (E.diagram.obj i) := (E.term i).delta

include dY ha hi in
/-- There is a unique natural transformation extending the given one whose
components are delta maps. -/
theorem existsUnique_lift :
    ∃! b : E.diagram ⟶ Y, (∀ i, IsDeltaMap p (b.app i).hom.toRingHom) ∧ E.unit ≫ b = a := by
  refine ⟨E.lift Q dY a ha hi, ⟨fun i ↦ (E.term i).isDeltaMap_lift _ _ _ _,
    E.unit_lift Q dY a ha hi⟩, fun b hb ↦ ?_⟩
  ext1
  funext i
  exact (E.term i).lift_ext (Q i) (a.app i) (ha i) (hi i) (hb.1 i)
    ((E.term i).isDeltaMap_lift _ _ _ _) (congrArg (fun c ↦ c.app i) hb.2)
    ((E.term i).unit_lift _ _ _ _)

end EnvelopeDiagram

end TauCeti.Prism
