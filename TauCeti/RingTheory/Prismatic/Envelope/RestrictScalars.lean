/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.DiagramLift
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Restriction of scalars on prismatic envelope diagrams

A change of the base algebra structure does not affect the universal
property of a prismatic envelope. This permits comparison of diagrams
over different bases, including semilinear maps over the Frobenius of
a crystalline base.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Prism

open DeltaRing

universe u v w

variable {p : ℕ} [Fact p.Prime] {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  (f : A →+* B)

local notation "U" => CommAlgCat.restrictScalars f

namespace RelativeEnvelope

variable {R : CommAlgCat.{w} B} [DeltaRing p R] {I : Ideal R} (E : RelativeEnvelope p R I)

/-- Change the base algebra structure of the chosen envelope. -/
@[expose] def restrict : RelativeEnvelope p ((U).obj R) I := by
  letI : Algebra A R := Algebra.compHom R f
  letI : Algebra A E.obj := Algebra.compHom E.obj f
  letI : IsScalarTower A R E.obj := .of_algebraMap_eq fun r ↦
    IsScalarTower.algebraMap_apply B R E.obj (f r)
  exact {
    mem_sup := E.mem_sup
    obj := (U).obj E.obj
    delta := E.delta
    algebra := E.algebra
    tower := inferInstanceAs (IsScalarTower A R E.obj)
    prism := E.prism
    isEnvelope := E.isEnvelope }

theorem restrict_unit : (E.restrict f).unit = (U).map E.unit := by
  apply ConcreteCategory.hom_ext
  intro x
  rfl

variable {S : CommAlgCat.{w} B} [DeltaRing p S] {J : Ideal S} (F : RelativeEnvelope p S J)
  (a : R ⟶ S) (ha : IsDeltaMap p a.hom.toRingHom) (hi : I.map a.hom.toRingHom ≤ J)

theorem restrict_map :
    (E.restrict f).map (F.restrict f) ((U).map a) ha hi = (U).map (E.map F a ha hi) := by
  apply ConcreteCategory.hom_ext
  intro x
  rfl

end RelativeEnvelope

namespace EnvelopeDiagram

variable {C : Type*} [Category* C] {X Y : C ⥤ CommAlgCat.{w} B}
  [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]
  (E : EnvelopeDiagram p X) (F : EnvelopeDiagram p Y)

/-- The delta structure on a term is unchanged by restriction of scalars. -/
local instance restrictDelta (i : C) : DeltaRing p ((X ⋙ (U)).obj i) :=
  inferInstanceAs (DeltaRing p (X.obj i))

/-- Restrict all the algebra structures while retaining the chosen envelopes. -/
@[expose] def restrict : EnvelopeDiagram p (X ⋙ (U)) where
  ideal := E.ideal
  delta a := E.delta a
  stable a := E.stable a
  term i := (E.term i).restrict f

/-- Restriction commutes with forming the diagram. -/
theorem restrict_diagram : (E.restrict f).diagram = E.diagram ⋙ (U) := by
  rfl

theorem restrict_unit : (E.restrict f).unit = Functor.whiskerRight E.unit (U) := by
  ext1
  funext i
  exact (E.term i).restrict_unit f

variable (a : X ⟶ Y) (ha : ∀ i, IsDeltaMap p (a.app i).hom.toRingHom)
  (hi : ∀ i, (E.ideal i).map (a.app i).hom.toRingHom ≤ F.ideal i)

theorem restrict_map :
    (E.restrict f).map (F.restrict f) (Functor.whiskerRight a (U)) ha hi =
      Functor.whiskerRight (E.map F a ha hi) (U) := by
  ext1
  funext i
  exact (E.term i).restrict_map f (F.term i) (a.app i) (ha i) (hi i)

variable {Z : C ⥤ CommAlgCat.{w} A} [∀ i, DeltaRing p (Z.obj i)] (G : EnvelopeDiagram p Z)
  (b : Z ⟶ X ⋙ CommAlgCat.restrictScalars f)
  (hb : ∀ i, IsDeltaMap p (b.app i).hom.toRingHom)
  (hj : ∀ i, (G.ideal i).map (b.app i).hom.toRingHom ≤ E.ideal i)

/-- The semilinear map of envelopes induced by a map of pairs over a change of base. -/
@[expose] def mapOver : G.diagram ⟶ E.diagram ⋙ (U) :=
  G.map (E.restrict f) b hb hj

@[reassoc] theorem unit_mapOver :
    G.unit ≫ E.mapOver f G b hb hj = b ≫ Functor.whiskerRight E.unit (U) :=
  G.unit_map (E.restrict f) b hb hj

theorem isDeltaMap_mapOver (i : C) :
    IsDeltaMap p ((E.mapOver f G b hb hj).app i).hom.toRingHom :=
  (G.term i).isDeltaMap_map ((E.term i).restrict f) (b.app i) (hb i) (hj i)

/-- Postcomposing a semilinear change of base with a change of presentation. -/
theorem mapOver_comp
    (hd : ∀ i, IsDeltaMap p ((b ≫ Functor.whiskerRight a (U)).app i).hom.toRingHom)
    (hk : ∀ i, (G.ideal i).map ((b ≫ Functor.whiskerRight a (U)).app i).hom.toRingHom ≤
      F.ideal i) :
    F.mapOver f G (b ≫ Functor.whiskerRight a (U)) hd hk =
      E.mapOver f G b hb hj ≫ Functor.whiskerRight (E.map F a ha hi) (U) :=
  G.map_comp (E.restrict f) b hb hj (F.restrict f) (Functor.whiskerRight a (U)) ha hi hd hk

end EnvelopeDiagram

end TauCeti.Prism
