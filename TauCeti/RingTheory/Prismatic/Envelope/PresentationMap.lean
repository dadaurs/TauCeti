/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.PresentationAlgebra

/-!
# Changes of presentation and Hodge–Tate reduction

A compatible map between two diagrams of presentations over the same
prism induces maps of the envelope diagrams. The reduction is semilinear in
the presented algebra. The source and target may use different orientations.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Prism.DiagramPresentation

open DeltaRing

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {C : Type*} [Category* C] {B X D Y : C ⥤ CommAlgCat.{v} A}
  [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]
  {R S : Type*} [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
  {T : DiagramPresentation p B X R} {U : DiagramPresentation p D Y S}

/-- A map of presentations over a given map of the presented algebras. -/
structure Map (T : DiagramPresentation p B X R) (U : DiagramPresentation p D Y S)
    (k : R →ₐ[A] S) where
  /-- Map between the original presenting algebras. -/
  ordinary : B ⟶ D
  /-- Map between the ambient delta algebras. -/
  ambient : X ⟶ Y
  /-- The square of inclusions commutes. -/
  comm : T.inclusion ≫ ambient = ordinary ≫ U.inclusion
  /-- Evaluation commutes with the specified map of the presented algebras. -/
  eval (i : C) (b : B.obj i) : U.eval i ((ordinary.app i).hom b) = k (T.eval i b)
  /-- The ambient maps preserve delta. -/
  delta (i : C) : IsDeltaMap p (ambient.app i).hom.toRingHom

namespace Map

variable {k : R →ₐ[A] S} (f : Map T U k) (P : Prism p A)

/-- A map of presentations carries all extended relations into the target
relations. -/
theorem relations_le (i : C) :
    (T.relations P i).map (f.ambient.app i).hom.toRingHom ≤ U.relations P i := by
  rw [relations, Ideal.map_sup, Ideal.map_map, Ideal.map_map]
  apply sup_le
  · have h : (f.ambient.app i).hom.toRingHom.comp (algebraMap A (X.obj i)) =
        algebraMap A (Y.obj i) := RingHom.ext (f.ambient.app i).hom.commutes
    rw [h]
    exact U.base_le P i
  · apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have he : (f.ambient.app i).hom ((T.inclusion.app i).hom b) =
        (U.inclusion.app i).hom ((f.ordinary.app i).hom b) :=
      ConcreteCategory.congr_hom (congrArg (fun a ↦ a.app i) f.comm) b
    change (f.ambient.app i).hom ((T.inclusion.app i).hom b) ∈ U.relations P i
    rw [he]
    apply U.mem_relations
    rw [f.eval, show T.eval i b = 0 from RingHom.mem_ker.mp hb, map_zero]

variable {P} (d e : P.Orientation)

/-- Induced map on envelopes. -/
@[expose] def onEnvelopes : (T.envelopes d).diagram ⟶ (U.envelopes e).diagram :=
  (T.envelopes d).map (U.envelopes e) f.ambient f.delta (f.relations_le P)

@[reassoc] theorem inclusion_onEnvelopes :
    T.inclusion ≫ (T.envelopes d).unit ≫ f.onEnvelopes d e =
      f.ordinary ≫ U.inclusion ≫ (U.envelopes e).unit := by
  unfold onEnvelopes
  erw [EnvelopeDiagram.unit_map, ← Category.assoc, f.comm, Category.assoc]

/-- Induced map of the ordinary reductions. -/
@[expose] def onReduction : T.hodgeTateDiagram d ⟶ U.hodgeTateDiagram e :=
  Functor.whiskerRight (f.onEnvelopes d e) (CommAlgCat.reduction P.ideal)

@[reassoc] theorem toHodgeTate_onReduction :
    T.toHodgeTate d ≫ f.onReduction d e = f.ordinary ≫ U.toHodgeTate e := by
  have h :
      Functor.whiskerLeft (T.envelopes d).diagram (CommAlgCat.toReduction P.ideal) ≫
        f.onReduction d e = f.onEnvelopes d e ≫
          Functor.whiskerLeft (U.envelopes e).diagram (CommAlgCat.toReduction P.ideal) := by
    ext1
    funext i
    exact ((CommAlgCat.toReduction P.ideal).naturality ((f.onEnvelopes d e).app i)).symm
  unfold toHodgeTate
  erw [Category.assoc, Category.assoc, h, inclusion_onEnvelopes_assoc]

/-- The reduced map is semilinear over the map of presented algebras. -/
theorem onReduction_siteMap (i : C) (r : R) :
    ((f.onReduction d e).app i).hom (T.siteMap d i r) = U.siteMap e i (k r) := by
  obtain ⟨x, rfl⟩ := T.surjective i r
  rw [siteMap_eval, ← f.eval, siteMap_eval]
  exact ConcreteCategory.congr_hom
    (congrArg (fun b ↦ b.app i) (f.toHodgeTate_onReduction d e)) x

local notation "res" => CommAlgCat.restrictScalars k.toRingHom

/-- Changing presentations gives a morphism over the source ring after
restricting scalars along the given map of the presented algebras. -/
@[expose] def onPresented : T.overPresented d ⟶ U.overPresented e ⋙ (res) where
  app i := by
    letI := (T.siteMap d i).toRingHom.toAlgebra
    letI := ((U.siteMap e i).toRingHom.comp k.toRingHom).toAlgebra
    letI : Algebra R ((U.overPresented e).obj i) := Algebra.compHom _ k.toRingHom
    exact CommAlgCat.ofHom {
      toRingHom := ((f.onReduction d e).app i).hom.toRingHom
      commutes' := f.onReduction_siteMap d e i }
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom ((f.onReduction d e).naturality g) x

theorem onPresented_apply (i : C) (x : T.hodgeTateAlgebra d i) :
    ((f.onPresented d e).app i).hom x = ((f.onReduction d e).app i).hom x := rfl

end Map

end TauCeti.Prism.DiagramPresentation
