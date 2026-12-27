/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.RestrictScalars
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange

/-!
# Linearization of a change of base for prismatic envelopes

A semilinear transformation of diagrams adjoints to a map out of the
termwise tensor product. For envelopes this gives the ordinary base
change comparison and identifies its restriction to the ambient algebras.
This does not assert that the tensor product is complete or that it is
itself a diagram of envelopes.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  {C : Type*} [Category* C]
  {X Z : C ⥤ CommAlgCat.{max v w} A} {Y T : C ⥤ CommAlgCat.{max v w} B}

namespace CommAlgCat

local notation "U" => restrictScalars (algebraMap A B)
local notation "L" => extendScalars A B
local notation "adj" => extendRestrictScalarsAdj A B

variable (a : X ⟶ Y ⋙ restrictScalars (algebraMap A B))

/-- Extension of a semilinear map by linearity, degree by degree. -/
@[expose, simps] def diagramLinearization : X ⋙ (L) ⟶ Y where
  app i := ((adj).homEquiv _ _).symm (a.app i)
  naturality i j f := by
    exact ((adj).homEquiv_naturality_left_symm (X.map f) (a.app j)).symm.trans
      ((congrArg ((adj).homEquiv _ _).symm (a.naturality f)).trans
        ((adj).homEquiv_naturality_right_symm (a.app i) (Y.map f)))

theorem diagramLinearization_tmul (i : C) (b : B) (x : X.obj i) :
    ((diagramLinearization a).app i).hom (b ⊗ₜ[A] x) =
      b • (show Y.obj i from (a.app i).hom x) := by
  rw [diagramLinearization_app, extendRestrictScalarsAdj_homEquiv]
  exact extendScalarsHomEquiv_symm_tmul A B _ _ _ _ _

theorem diagramLinearization_precomp (f : Z ⟶ X) :
    diagramLinearization (f ≫ a) = Functor.whiskerRight f (L) ≫ diagramLinearization a := by
  apply NatTrans.ext
  funext i
  exact (adj).homEquiv_naturality_left_symm (f.app i) (a.app i)

theorem diagramLinearization_postcomp (g : Y ⟶ T) :
    diagramLinearization (a ≫ Functor.whiskerRight g (U)) = diagramLinearization a ≫ g := by
  apply NatTrans.ext
  funext i
  exact (adj).homEquiv_naturality_right_symm (a.app i) (g.app i)

end CommAlgCat

namespace TauCeti.Prism.EnvelopeDiagram

open DeltaRing _root_.CommAlgCat

attribute [local instance] restrictDelta

variable {p : ℕ} [Fact p.Prime] [∀ i, DeltaRing p (X.obj i)] [∀ i, DeltaRing p (Y.obj i)]
  (E : EnvelopeDiagram p X) (F : EnvelopeDiagram p Y)
  (a : X ⟶ Y ⋙ CommAlgCat.restrictScalars (algebraMap A B))
  (ha : ∀ i, IsDeltaMap p (a.app i).hom.toRingHom)
  (hi : ∀ i, (E.ideal i).map (a.app i).hom.toRingHom ≤ F.ideal i)

/-- The ordinary base change comparison, before completion. -/
@[expose] def linearization : E.diagram ⋙ extendScalars A B ⟶ F.diagram :=
  diagramLinearization (F.mapOver (algebraMap A B) E a ha hi)

theorem linearization_tmul (i : C) (b : B) (x : E.diagram.obj i) :
    ((E.linearization F a ha hi).app i).hom (b ⊗ₜ[A] x) =
      b • (show F.diagram.obj i from ((F.mapOver (algebraMap A B) E a ha hi).app i).hom x) :=
  diagramLinearization_tmul _ _ _ _

@[reassoc] theorem unit_linearization :
    Functor.whiskerRight E.unit (extendScalars A B) ≫ E.linearization F a ha hi =
      diagramLinearization a ≫ F.unit := by
  unfold linearization
  rw [← diagramLinearization_precomp, unit_mapOver, diagramLinearization_postcomp]

end TauCeti.Prism.EnvelopeDiagram
