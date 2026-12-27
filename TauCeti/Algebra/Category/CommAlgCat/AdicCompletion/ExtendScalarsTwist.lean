/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ExtendScalarsTwist
public import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion.Basic
public import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Semilinear maps on completed scalar extensions

The extension of a semilinear map of diagrams to completed tensor products
acts on both factors. For completion at an integer the formula on pure
tensors determines the map into any separated target.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe u

variable {R R' S S' : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
  [Algebra R S] [Algebra R' S'] {C : Type*} [Category* C]
  {X : C ⥤ CommAlgCat.{u} R} {Y : C ⥤ CommAlgCat.{u} R'}

local notation "L" => extendScalars R S
local notation "K" => extendScalars R' S'

variable (f : R →+* R') (g : S →+* S')
  (h : g.comp (algebraMap R S) = (algebraMap R' S').comp f)
  (a : X ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⟶
    Y ⋙ forget₂ (CommAlgCat.{u} R') CommRingCat.{u})
  (ha : ∀ i, ((a.app i).hom : X.obj i →+* Y.obj i).comp (algebraMap R (X.obj i)) =
    (algebraMap R' (Y.obj i)).comp f)
  {I : Ideal S} {J : Ideal S'} (hI : I.map g ≤ J)

/-- The simultaneous action on coefficients and the diagram in completed
scalar extension. -/
@[expose] def completedScalarsTwist :
    ((X ⋙ (L)) ⋙ adicCompletion S I) ⋙ forget₂ (CommAlgCat.{u} S) CommRingCat.{u} ⟶
      ((Y ⋙ (K)) ⋙ adicCompletion S' J) ⋙ forget₂ (CommAlgCat.{u} S') CommRingCat.{u} :=
  adicCompletionTwist hI (extendScalarsTwist f g h a ha)
    (extendScalarsTwist_comp_algebraMap f g h a ha)

theorem completedScalarsTwist_tmul (i : C) (s : S) (x : X.obj i) :
    ((completedScalarsTwist f g h a ha hI).app i).hom
        (((adicCompletionOf S I).app ((L).obj (X.obj i))).hom (s ⊗ₜ[R] x)) =
      ((adicCompletionOf S' J).app ((K).obj (Y.obj i))).hom
        (g s ⊗ₜ[R'] (show Y.obj i from (a.app i).hom x)) := by
  let v := extendScalarsTwist f g h a ha
  have he := adicCompletionTwist_app_of hI v
    (extendScalarsTwist_comp_algebraMap f g h a ha) i (s ⊗ₜ[R] x)
  erw [adicCompletionOf_app_hom S I ((L).obj (X.obj i)),
    adicCompletionOf_app_hom S' J ((K).obj (Y.obj i))]
  exact he.trans (congrArg (AdicCompletion.of (J.map (algebraMap S' ((Y ⋙ (K)).obj i)))
    ((Y ⋙ (K)).obj i))
    (extendScalarsTwist_tmul f g h a ha i s x))

theorem completedScalarsTwist_comp_algebraMap (i : C) :
    ((completedScalarsTwist f g h a ha hI).app i).hom.comp
        (algebraMap S ((adicCompletion S I).obj ((L).obj (X.obj i)))) =
      (algebraMap S' ((adicCompletion S' J).obj ((K).obj (Y.obj i)))).comp g :=
  adicCompletionTwist_app_comp_algebraMap hI (extendScalarsTwist f g h a ha)
    (extendScalarsTwist_comp_algebraMap f g h a ha) i

variable (n : ℕ) (D : CommAlgCat.{u} R) {T : Type*} [CommRing T]
  [IsHausdorff (Ideal.span {(n : T)}) T]

local notation "M" => Ideal.span {(n : S)}
local notation "η" => adicCompletionOf S (M)

/-- Ring maps to a separated target out of an integer-adically completed
tensor product are determined by pure tensors. -/
theorem completedScalars_ringHom_ext
    {u v : (adicCompletion S (M)).obj ((L).obj D) →+* T}
    (he : ∀ (s : S) (x : D), u (((η).app ((L).obj D)).hom (s ⊗ₜ[R] x)) =
      v (((η).app ((L).obj D)).hom (s ⊗ₜ[R] x))) : u = v := by
  refine AdicCompletion.ringHom_ext (R := ((L).obj D))
    (I := (M).map (algebraMap S ((L).obj D))) (J := Ideal.span {(n : T)})
    (g := u) (h := v) ?_ ?_ ?_ ?_
  · rw [Ideal.map_span_natCast]
    exact Submodule.fg_span_singleton _
  · rw [Ideal.map_map]
    refine le_trans (Ideal.map_span_natCast _ n).le ?_
    exact Ideal.span_natCast_le_comap
  · rw [Ideal.map_map]
    refine le_trans (Ideal.map_span_natCast _ n).le ?_
    exact Ideal.span_natCast_le_comap
  · apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | tmul s x =>
      have e := he s x
      erw [adicCompletionOf_app_hom S (M) ((L).obj D)] at e
      exact e

end CommAlgCat
