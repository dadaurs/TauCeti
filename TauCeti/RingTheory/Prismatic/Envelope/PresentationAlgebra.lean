/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.Prismatic.Envelope.PresentationReduction

/-!
# The Hodge–Tate diagram as algebras over the presented ring

The factorization through evaluation equips each reduced envelope with
an algebra structure over the presented ring. Restricting scalars back
to the prism recovers the original reduction diagram, via the identity
on underlying rings.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.Prism.DiagramPresentation

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {C : Type*} [Category* C] {B X : C ⥤ CommAlgCat.{v} A}
  [∀ i, DeltaRing p (X.obj i)] {R : Type*} [CommRing R] [Algebra A R]
  (T : DiagramPresentation p B X R) (d : P.Orientation)

/-- A reduced envelope over the presented ring. -/
@[expose] def hodgeTateAlgebra (i : C) : CommAlgCat.{v} R :=
  letI := (T.siteMap d i).toRingHom.toAlgebra
  CommAlgCat.of R ((T.hodgeTateDiagram d).obj i)

theorem hodgeTateAlgebra_algebraMap (i : C) (r : R) :
    algebraMap R (T.hodgeTateAlgebra d i) r = T.siteMap d i r := rfl

/-- Transition maps respect the algebra structures over the presented ring. -/
@[expose] def hodgeTateMap {i j : C} (f : i ⟶ j) :
    T.hodgeTateAlgebra d i ⟶ T.hodgeTateAlgebra d j :=
  letI := (T.siteMap d i).toRingHom.toAlgebra
  letI := (T.siteMap d j).toRingHom.toAlgebra
  CommAlgCat.ofHom {
    toRingHom := ((T.hodgeTateDiagram d).map f).hom.toRingHom
    commutes' := T.siteMap_naturality d f }

/-- The Hodge–Tate diagram over the presented ring. -/
@[expose, simps] def overPresented : C ⥤ CommAlgCat.{v} R where
  obj := T.hodgeTateAlgebra d
  map f := T.hodgeTateMap d f
  map_id i := by
    ext x
    exact ConcreteCategory.congr_hom ((T.hodgeTateDiagram d).map_id i) x
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom ((T.hodgeTateDiagram d).map_comp f g) x

private def isoFromEquiv {U V : CommAlgCat.{v} A} (e : U ≃+* V)
    (h : ∀ a, e (algebraMap A U a) = algebraMap A V a) : U ≅ V :=
  CommAlgCat.isoMk (AlgEquiv.ofCommutes e h)

local notation "U" => CommAlgCat.restrictScalars (algebraMap A R)

/-- Restriction to the base does not change the underlying ring. -/
def restrictIsoApp (i : C) :
    (U).obj (T.hodgeTateAlgebra d i) ≅ (T.hodgeTateDiagram d).obj i :=
  isoFromEquiv (RingEquiv.refl _) (T.siteMap d i).commutes

theorem restrictIsoApp_hom_apply (i : C) (x : T.hodgeTateAlgebra d i) :
    (T.restrictIsoApp d i).hom.hom x = x := by
  unfold restrictIsoApp isoFromEquiv
  rfl

/-- Restricting scalars to the prism recovers the ordinary quotient diagram. -/
def overPresentedRestrictIso : T.overPresented d ⋙ (U) ≅ T.hodgeTateDiagram d :=
  NatIso.ofComponents (T.restrictIsoApp d) (by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro x
    exact (T.restrictIsoApp_hom_apply d j ((T.hodgeTateMap d f).hom x)).trans
      (congrArg ((T.hodgeTateDiagram d).map f).hom (T.restrictIsoApp_hom_apply d i x).symm))

end TauCeti.Prism.DiagramPresentation
