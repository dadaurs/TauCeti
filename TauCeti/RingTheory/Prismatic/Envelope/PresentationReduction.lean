/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.RingTheory.Prismatic.Envelope.PresentationDiagram

/-!
# The augmentation of the Hodge–Tate diagram of a presentation

After reducing the envelope diagram by the base prism ideal, the maps
from the presenting algebras factor uniquely through evaluation. The
resulting algebra maps from the presented ring are compatible with
all arrows, including codegeneracies in a Čech presentation.
-/

public noncomputable section

open CategoryTheory CommAlgCat

namespace TauCeti.Prism.DiagramPresentation

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {C : Type*} [Category* C] {B X : C ⥤ CommAlgCat.{v} A}
  [∀ i, DeltaRing p (X.obj i)] {R : Type*} [CommRing R] [Algebra A R]
  (T : DiagramPresentation p B X R) (d : P.Orientation)

/-- Reduction of the envelope diagram by the base prism ideal. -/
abbrev hodgeTateDiagram := (T.envelopes d).diagram ⋙ reduction P.ideal

/-- The composite of the inclusion, the envelope map and reduction. -/
@[expose] def toHodgeTate : B ⟶ T.hodgeTateDiagram d :=
  T.inclusion ≫ (T.envelopes d).unit ≫
    Functor.whiskerLeft (T.envelopes d).diagram (toReduction P.ideal)

theorem toHodgeTate_apply (i : C) (x : B.obj i) :
    ((T.toHodgeTate d).app i).hom x = Ideal.Quotient.mk
      (P.ideal.map (algebraMap A ((T.envelopes d).term i).obj))
      (algebraMap (X.obj i) ((T.envelopes d).term i).obj ((T.inclusion.app i).hom x)) := by
  change ((toReduction P.ideal).app ((T.envelopes d).term i).obj).hom _ = _
  rw [toReduction_app]
  exact quotientMk_apply _ _

/-- The ordinary relations vanish after Hodge–Tate reduction. -/
theorem ker_eval_le (i : C) :
    RingHom.ker (T.eval i).toRingHom ≤ RingHom.ker ((T.toHodgeTate d).app i).hom.toRingHom := by
  intro x hx
  rw [RingHom.mem_ker]
  change ((T.toHodgeTate d).app i).hom x = 0
  erw [toHodgeTate_apply, Ideal.Quotient.eq_zero_iff_mem, T.prism_ideal d i]
  exact ((T.envelopes d).term i).isEnvelope.map_le
    (Ideal.mem_map_of_mem _ (T.mem_relations P (RingHom.mem_ker.mp hx)))

/-- The induced map from the presented algebra into the reduced prism. -/
@[expose] def siteMap (i : C) : R →ₐ[A] (T.hodgeTateDiagram d).obj i :=
  AlgHom.liftOfSurjective (T.eval i) (T.surjective i) ((T.toHodgeTate d).app i).hom
    (T.ker_eval_le d i)

theorem siteMap_eval (i : C) (x : B.obj i) :
    T.siteMap d i (T.eval i x) = ((T.toHodgeTate d).app i).hom x :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

theorem siteMap_unique (i : C) (a : R →ₐ[A] (T.hodgeTateDiagram d).obj i)
    (ha : ∀ x, a (T.eval i x) = ((T.toHodgeTate d).app i).hom x) :
    a = T.siteMap d i := by
  ext r
  obtain ⟨x, rfl⟩ := T.surjective i r
  exact (ha x).trans (T.siteMap_eval d i x).symm

/-- All transition maps preserve the algebra maps from the presented ring. -/
theorem siteMap_naturality {i j : C} (f : i ⟶ j) (r : R) :
    ((T.hodgeTateDiagram d).map f).hom (T.siteMap d i r) = T.siteMap d j r := by
  obtain ⟨x, rfl⟩ := T.surjective i r
  rw [siteMap_eval]
  refine (ConcreteCategory.congr_hom ((T.toHodgeTate d).naturality f).symm x).trans ?_
  exact (T.siteMap_eval d j ((B.map f).hom x)).symm.trans
    (congrArg (T.siteMap d j) (T.compatible f x))

end TauCeti.Prism.DiagramPresentation
