/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapReversal
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapTwist
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpan
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SpanComparison

/-!
# The map of mapping spaces induced by the contravariant functor

A parameterized family of arrows in the opposite quasicategory is sent to
the family of spans given by the reversed arrows and identity right legs.
In the twisted-arrow description, the parameter is read on upper endpoints.
This gives a formula for the map on entire two-sided mapping spaces.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite

namespace SSet

variable {X Y C K : SSet.{u}}

lemma mappingSpace.familyEquiv_map (x y : X _⦋0⦌) (f : X ⟶ Y)
    (g : K ⟶ X.mappingSpace x y) :
    (mappingSpace.familyEquiv _ _ (g ≫ mappingSpace.map x y f)).val =
      (mappingSpace.familyEquiv _ _ g).val ≫ f := by
  rw [mappingSpace.familyEquiv_apply, Category.assoc, mappingSpace.map_ι, ← Category.assoc,
    uncurry_natural_right, mappingSpace.familyEquiv_apply]

namespace corr.spanAnima

variable [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- Explicit transport of the endpoints of a span anima. -/
noncomputable def changeEndpoints (E : Set (C _⦋1⦌))
    {x y x' y' : C _⦋0⦌} (hx : x = x') (hy : y = y') :
    spanAnima E x y ≅ spanAnima E x' y' :=
  eqToIso (by rw [hx, hy])

lemma homEquiv_changeEndpoints {x y x' y' : C _⦋0⦌} (hx : x = x') (hy : y = y')
    (g : K ⟶ spanAnima E x y) :
    (diagramAnima.homEquiv _ _ _ (g ≫ (changeEndpoints E hx hy).hom)).val =
      (diagramAnima.homEquiv _ _ _ g).val := by
  subst x' y'
  change (diagramAnima.homEquiv _ _ _ (g ≫ 𝟙 _)).val = _
  rw [Category.comp_id]

lemma homEquiv_apply (hE : IsGeometricSetup C E) (x y : (corr C E) _⦋0⦌)
    (g : K ⟶ (corr C E).mappingSpace x y) :
    (diagramAnima.homEquiv _ _ _ (homEquiv x y hE K g)).val =
      family (mappingSpace.familyEquiv x y g).val := by
  simp only [homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The arrow in the reversed family is the left leg of the span. -/
lemma family_contravariant (hE : IsGeometricSetup C E) (p : Δ[1] ⊗ K ⟶ C.op) :
    family (p ≫ contravariant hE) =
      shape.obj ⦋1⦌ ◁ upperProjection K ≫ upper ⦋1⦌ ▷ K.op ≫ mappingSpace.reverseFamily p := by
  unfold family
  rw [toTwistedArrow_precomp, toTwistedArrow_contravariant, upperProjection_comp,
    upperProjection_tensor]
  let d : shape.obj ⦋1⦌ ⟶ twistedArrow.obj Δ[1] := twistedArrowIso.inv.app ⦋1⦌
  let b : Δ[1] ⟶ Δ[1].op := (stdSimplex.opIso ⦋1⦌).inv
  let q : Δ[1].op ⊗ K.op ⟶ C := (opEquivalence.toAdjunction.homEquiv (Δ[1] ⊗ K) C).symm p
  have h : d ≫ upperProjection Δ[1] = upper ⦋1⦌ ≫ b := upperProjection_stdSimplex _
  have hr : mappingSpace.reverseFamily p = b ▷ K.op ≫ q := by
    change (b ▷ K.op) ≫ q ≫ 𝟙 C = _
    rw [Category.comp_id]
  rw [hr]
  change d ▷ twistedArrow.obj K ≫ (upperProjection Δ[1] ⊗ₘ upperProjection K) ≫ q = _
  rw [tensorHom_def_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc]

/-- Evaluation on an arbitrary parameter, before choosing the geometric setup. -/
lemma homEquiv_comp_contravariant (hE : IsGeometricSetup C E) (x y : C.op _⦋0⦌)
    (g : K ⟶ C.op.mappingSpace x y) :
    (diagramAnima.homEquiv _ _ _ (homEquiv _ _ hE K
      (g ≫ mappingSpace.map x y (contravariant hE)))).val =
      shape.obj ⦋1⦌ ◁ upperProjection K ≫ upper ⦋1⦌ ▷ K.op ≫
        (mappingSpace.familyEquiv _ _ (mappingSpace.reverseEquiv x y g)).val := by
  rw [homEquiv_apply, mappingSpace.familyEquiv_map, family_contravariant,
    mappingSpace.familyEquiv_reverseEquiv]

/-- Formula for the whole map on mapping spaces in the minimal setup. -/
theorem homEquiv_contravariant (x y : C.op _⦋0⦌) :
    homEquiv _ _ isGeometricSetup_core _
        (mappingSpace.map x y (contravariant isGeometricSetup_core)) =
      upperProjection (C.op.mappingSpace x y : SSet) ≫
        (mappingSpace.reversalIso x y).hom ≫ inclusion _ _ ≫
          (changeEndpoints _ (obj_contravariant isGeometricSetup_core x).symm
            (obj_contravariant isGeometricSetup_core y).symm).hom := by
  apply (diagramAnima.homEquiv _ _ _).injective
  apply Subtype.ext
  rw [← Category.id_comp (mappingSpace.map _ _ _), homEquiv_comp_contravariant,
    diagramAnima.homEquiv_comp, ← Category.assoc (mappingSpace.reversalIso x y).hom,
    homEquiv_changeEndpoints,
    homEquiv_comp_inclusion, mappingSpace.reversalIso_hom]

end corr.spanAnima

end SSet
