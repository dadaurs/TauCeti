/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.ULift
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactPartULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FreeCompletion
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

/-!
# The quasicategory `Rex_κ` does not depend on the ambient universe

Let `κ` be an uncountable cardinal in the universe `w`. The objects of `SSet.RexCardinal κ` are the
quasicategories in an ambient universe that are equivalent to a `w`-small idempotent complete
quasicategory with `κ`-small colimits. We show that the universe lift is an equivalence from
`Rex_κ` with ambient universe `w` to `Rex_κ` with any larger ambient universe.

## Main definitions

* `SSet.uliftRex`: the universe lift as a functor between the two versions of `Rex_κ`.

## Main results

* `SSet.preservesCardinalSmallColimits_uliftFunctor_map_iff`: a functor preserves `κ`-small colimits
  if and only if its universe lift does.
* `SSet.isCategoricalEquivalence_uliftRex`: the functor `SSet.uliftRex` is an equivalence.
-/

public section

open CategoryTheory Simplicial Opposite

universe w v

namespace SSet

open QCat CatInftyΔ

variable {κ : Cardinal.{w}}

private lemma preservesCardinalSmallColimits_iff_shapes {C D : SSet.{v}} (f : C ⟶ D) :
    PreservesCardinalSmallColimits f κ ↔ ∀ K : SSet.{v}, HasCardinalLT K.N κ →
      ∀ φ : join K Δ[0] ⟶ C, IsColimitCocone φ → IsColimitCocone (φ ≫ f) := by
  have h (K : SSet.{v}) := preservesColimitsOfShapes_iff_isColimit_map (K := fun _ : Unit ↦ K) f
  exact ⟨fun H K hK ↦ (h K).2 (fun _ _ _ h' _ hc ↦ H.isColimit_map hK h' hc) (),
    fun H ↦ ⟨fun K hK _ _ h' _ hc ↦ (h K).1 (fun _ ↦ H K hK) () _ _ h' _ hc⟩⟩

/-- A map of small simplicial sets preserves `κ`-small colimits if and only if its universe lift
does. -/
theorem preservesCardinalSmallColimits_uliftFunctor_map_iff {C D : SSet.{w}} (f : C ⟶ D) :
    PreservesCardinalSmallColimits (uliftFunctor.{v}.map f) κ ↔
      PreservesCardinalSmallColimits f κ := by
  rw [preservesCardinalSmallColimits_iff_shapes, preservesCardinalSmallColimits_iff_shapes]
  constructor
  · intro h K hK φ hφ
    have := h _ ((hasCardinalLT_N_uliftFunctor_obj_iff.{w, v} K).2 hK) (uliftCocone φ)
      ((isColimitCocone_uliftCocone_iff φ).2 hφ)
    rwa [← uliftCocone_comp, isColimitCocone_uliftCocone_iff] at this
  · intro h K hK ψ hψ
    have := small_of_hasCardinalLT.{w, v} hK
    obtain ⟨L, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, v} K
    obtain ⟨φ, hφ⟩ := uliftCocone_bijective.2 (join.map e.hom (𝟙 _) ≫ ψ)
    rw [← isColimitCocone_map_comp_iff e.hom, ← Category.assoc, ← hφ, ← uliftCocone_comp,
      isColimitCocone_uliftCocone_iff]
    refine h L ((hasCardinalLT_N_uliftFunctor_obj_iff.{w, v} L).1
      ((hasCardinalLT_N_iff_of_iso e).2 hK)) φ ?_
    rwa [← isColimitCocone_uliftCocone_iff.{v}, hφ, isColimitCocone_map_comp_iff]

/-- The universe lift of a small object of `Rex_κ` is an object of `Rex_κ`. -/
lemma IsRexObject.ulift (hκ : Cardinal.aleph0 < κ) {A : QCat.{w}} (hA : IsRexObject.{w, w} κ A) :
    IsRexObject.{w, max w v} κ (QCat.ulift.{v} A) :=
  have := hA.hasCardinalSmallColimits
  have := hasCardinalSmallColimits_uliftFunctor_obj.{w, v} (κ := κ) A.obj
  isRexObject_uliftFunctor.{w, v} hκ A.obj

/-- A small quasicategory is an object of `Rex_κ` if its universe lift is. -/
lemma IsRexObject.of_ulift (hκ : Cardinal.aleph0 < κ) {A : QCat.{w}}
    (hA : IsRexObject.{w, max w v} κ (QCat.ulift.{v} A)) : IsRexObject.{w, w} κ A := by
  have : (uliftFunctor.{v}.obj A.obj).HasCardinalSmallColimits κ := hA.hasCardinalSmallColimits
  have : A.obj.HasCardinalSmallColimits κ := hasCardinalSmallColimits_of_uliftFunctor_obj.{w, v}
  have := hasCardinalSmallColimits_uliftFunctor_obj.{w, w} (κ := κ) A.obj
  have : IsIso (ObjectProperty.homMk (uliftFunctorTrivial.{w, w}.inv.app A.obj) :
      A ⟶ ⟨uliftFunctor.{w}.obj A.obj, inferInstance⟩) :=
    ⟨ObjectProperty.homMk (uliftFunctorTrivial.{w, w}.hom.app A.obj),
      ObjectProperty.hom_ext _ (uliftFunctorTrivial.{w, w}.app A.obj).inv_hom_id,
      ObjectProperty.hom_ext _ (uliftFunctorTrivial.{w, w}.app A.obj).hom_inv_id⟩
  exact .of_isCategoricalEquivalence (.of_isIso (ObjectProperty.homMk
    (uliftFunctorTrivial.{w, w}.inv.app A.obj)))
    (isRexObject_uliftFunctor.{w, w} hκ A.obj)

/-- The functor from the universe lift of `Rex_κ` to the version of `Rex_κ` with a larger ambient
universe that sends a small quasicategory to its universe lift. -/
noncomputable def uliftRex (hκ : Cardinal.aleph0 < κ) :
    uliftFunctor.{max w v + 1}.obj (RexCardinal.{w, w} κ) ⟶ RexCardinal.{w, max w v} κ :=
  uliftNerve.{v, w} (fun _ hX ↦ hX.ulift hκ)
    fun _ _ f _ _ ↦ preservesCardinalSmallColimits_uliftFunctor_map_iff f.hom

lemma uliftRex_app_vertex (hκ : Cardinal.aleph0 < κ) (A : QCat.{w}) (hA : IsRexObject.{w, w} κ A) :
    (uliftRex.{w, v} hκ).app _ ((RexCardinal.{w, w} κ).uliftFunctorObjEquiv _ (vertex _ _ A hA)) =
      vertex _ _ (QCat.ulift.{v} A) (hA.ulift hκ) :=
  uliftNerve_app_vertex _ _ A hA

/-- **`Rex_κ` does not depend on the ambient universe.** -/
theorem isCategoricalEquivalence_uliftRex (hκ : Cardinal.aleph0 < κ) :
    IsCategoricalEquivalence
      (X := ⟨uliftFunctor.{max w v + 1}.obj (RexCardinal.{w, w} κ), inferInstance⟩)
      (Y := ⟨RexCardinal.{w, max w v} κ, inferInstance⟩)
      (ObjectProperty.homMk (uliftRex.{w, v} hκ)) := by
  refine (isCategoricalEquivalence_iff _).2
    ⟨isWeakHomotopyEquivalence_rightMappingSpace_map_uliftNerve _ _, fun y ↦ ?_⟩
  obtain ⟨L, _, hL, e, he⟩ := exists_isEquivalence_rexCardinal.{w, v} y
  have : Quasicategory L := (quasicategory_uliftFunctor_obj_iff L).1 inferInstance
  have hL' : IsRexObject.{w, w} κ ⟨L, inferInstance⟩ := .of_ulift.{w, v} hκ hL
  have h := uliftRex_app_vertex.{w, v} hκ ⟨L, inferInstance⟩ hL'
  exact ⟨_, e.ofEq h.symm rfl, (Edge.isEquivalence_ofEq_iff _ _).2 he⟩

end SSet
