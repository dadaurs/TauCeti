/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanCovariant
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanWideClosure
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.BeckProjection
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Homotopy

/-!
# The wide subcategory of covariant correspondences

Spans with left leg in another geometric setup are closed under composition,
by base change. Taking the minimal class on the left gives a wide subcategory
through which the covariant functor factors, bijectively on objects.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {C K : SSet.{u}} {E F : Set (C _⦋1⦌)}

/-- The wide subcategory of correspondences with left leg in F. -/
def leftLegSubcategory (C : SSet.{u}) (E F : Set (C _⦋1⦌)) : (corr C E).Subcomplex :=
  wideSubcategory (corr C E) (fstLeg ⁻¹' F)

lemma fstLeg_mem_of_comp (hF : IsGeometricSetup C F) (t : (corr C E) _⦋2⦌)
    (ha : fstLeg ((corr C E).δ 2 t) ∈ F) (hb : fstLeg ((corr C E).δ 0 t) ∈ F) :
    fstLeg ((corr C E).δ 1 t) ∈ F := by
  obtain ⟨l, hl₂, hl₀, hl₁⟩ := fstLeg_comp t
  rw [← hl₁]
  apply hF.mem_of_δ_two_of_δ_zero
  · rw [hl₂]
    apply hF.edgeSnd_mem_of_isPullbackSquare (isPullbackSquare t)
    rwa [edgeSnd_one]
  · rwa [hl₀]

lemma fstLeg_id_mem (hF : IsGeometricSetup C F) (x : (corr C E) _⦋0⦌) :
    fstLeg (Edge.id x).edge ∈ F := by
  rw [fstLeg_id]
  exact hF.mem_of_isEquivalence _ (Edge.isEquivalence_id _)

lemma leftLegSubcategory_obj_one (hF : IsGeometricSetup C F) :
    (leftLegSubcategory C E F).obj (op ⦋1⦌) = fstLeg ⁻¹' F :=
  wideSubcategory.obj_one_eq (fstLeg_id_mem hF)

theorem innerFibration_leftLegSubcategory_ι (hF : IsGeometricSetup C F) :
    InnerFibration (leftLegSubcategory C E F).ι :=
  wideSubcategory.innerFibration_ι (fstLeg_id_mem hF) (fstLeg_mem_of_comp hF)

variable [Quasicategory C]

theorem quasicategory_leftLegSubcategory (hE : IsGeometricSetup C E)
    (hF : IsGeometricSetup C F) : Quasicategory (leftLegSubcategory C E F : SSet) := by
  have := quasicategory hE
  have := innerFibration_leftLegSubcategory_ι (E := E) hF
  exact quasicategory_of_innerFibration (leftLegSubcategory C E F).ι

lemma toTwistedArrow_comp_covariant (p : K ⟶ (wideSubcategory C E : SSet)) :
    toTwistedArrow (p ≫ covariant E) =
      twistedArrowProjection.app K ≫ p ≫ (wideSubcategory C E).ι := by
  rw [toTwistedArrow_precomp, toTwistedArrow_covariant, ← Category.assoc,
    twistedArrowProjection.naturality, Functor.id_map, Category.assoc]

instance mono_covariant : Mono (covariant E) where
  right_cancellation {K} p q h := by
    have e := congrArg toTwistedArrow h
    rw [toTwistedArrow_comp_covariant, toTwistedArrow_comp_covariant,
      cancel_epi, cancel_mono] at e
    exact e

/-- Covariant arrows as correspondences with invertible left leg. -/
def covariantLift (E : Set (C _⦋1⦌)) :
    (wideSubcategory C E : SSet) ⟶ (leftLegSubcategory C E (C.core.obj (op ⦋1⦌)) : SSet) :=
  Subcomplex.lift (covariant E) ((range_le_wideSubcategory_iff _).2 fun s ↦ by
    change fstLeg ((covariant E).app _ s) ∈ C.core.obj (op ⦋1⦌)
    rw [fstLeg_covariant]
    exact isGeometricSetup_core.mem_of_isEquivalence _ (Edge.isEquivalence_id _))

@[reassoc (attr := simp)]
lemma covariantLift_ι :
    covariantLift E ≫ (leftLegSubcategory C E (C.core.obj (op ⦋1⦌))).ι = covariant E := rfl

instance mono_covariantLift : Mono (covariantLift E) :=
  mono_of_mono_fac (covariantLift_ι (E := E))

theorem bijective_covariant_obj (hE : IsGeometricSetup C E) :
    Function.Bijective ((covariant E).app (op ⦋0⦌)) := by
  refine ⟨(mono_iff_injective _).1 inferInstance, fun s ↦ ?_⟩
  refine ⟨⟨obj s, hE.mem_wideSubcategory_zero _⟩, obj_injective ?_⟩
  rw [obj_covariant]

theorem bijective_covariantLift_obj (hE : IsGeometricSetup C E) :
    Function.Bijective ((covariantLift E).app (op ⦋0⦌)) := by
  refine ⟨(mono_iff_injective _).1 inferInstance, fun s ↦ ?_⟩
  obtain ⟨x, hx⟩ := (bijective_covariant_obj hE).2 s.val
  exact ⟨x, Subtype.ext hx⟩

end SSet.corr
