/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushoutBaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Action
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesianDual
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberAdjoint
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PullbackFamily
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalTransfer
import TauCeti.CategoryTheory.Bicategory.Adjunction.OfIso

/-!
# Adjunctions between the functors of a fibration over the correspondences

Let `p : X ⟶ C` be a Cartesian fibration and `π : Y ⟶ corr C E` a coCartesian fibration with
equivalent fibres and the same pullback functors `f^*`. If the functor `f_!` of `π` is given by the
coCartesian lifts of `f` along `p`, then it is left adjoint to `f^*`. If it is given by the
Cartesian lifts of `f` along the coCartesian dual of `p`, then it is right adjoint to `f^*`.

## Main statements

* `SSet.corr.isPushforward_pullbackFunctor`, `SSet.corr.isPushforward_pushforwardFunctor`: the
  functors `f^*` and `f_!` are given by coCartesian pushforward.
* `SSet.corr.nonempty_adjunction_pushforwardFunctor_pullbackFunctor`: `f_!` is left adjoint
  to `f^*`.
* `SSet.corr.nonempty_adjunction_pullbackFunctor_pushforwardFunctor`: `f_!` is right adjoint
  to `f^*`.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {C X Y : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E)
  {π : Y ⟶ corr C E} [CoCartesianFibration π] {x y : C _⦋0⦌}

variable (π) in
/-- The functor `f^*` is given by coCartesian pushforward along the reversed edge `f`. -/
theorem isPushforward_pullbackFunctor (f : C.Edge x y) :
    IsPushforward π (spanEdge hE (.backward hE f)).edge (fiber π (vertex hE y)).ι
      ((pullbackFunctor hE π f).hom ≫ (fiber π (vertex hE x)).ι) :=
  CoCartesianTransport.isPushforward _

variable (π) in
/-- The functor `f_!` is given by coCartesian pushforward along the edge `f`. -/
theorem isPushforward_pushforwardFunctor (f : C.Edge x y) (hf : f.edge ∈ E) :
    IsPushforward π (spanEdge hE (.forward f hf)).edge (fiber π (vertex hE x)).ι
      ((pushforwardFunctor hE π f hf).hom ≫ (fiber π (vertex hE y)).ι) :=
  CoCartesianTransport.isPushforward _

variable {p : X ⟶ C} [CartesianFibration p]
  {e : ∀ c : C _⦋0⦌, (fiber p c : SSet) ⟶ (fiber π ((objEquiv hE).symm c) : SSet)}
  (he : ∀ c, QCat.IsCategoricalEquivalence (X := ⟨(fiber p c : SSet), inferInstance⟩)
    (Y := ⟨(fiber π ((objEquiv hE).symm c) : SSet), inferInstance⟩) (ObjectProperty.homMk (e c)))
  (he' : ∀ {A : SSet.{u}} (f : C _⦋1⦌) (u : A ⟶ (fiber p (C.δ 1 f) : SSet))
    (v : A ⟶ (fiber p (C.δ 0 f) : SSet)),
    IsPullbackFamily p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι) →
      IsPushforward π (contravariantEdge hE f) (v ≫ e _ ≫ (fiber π _).ι) (u ≫ e _ ≫ (fiber π _).ι))

include he he' in
/-- If the functor `f_!` is given by the coCartesian lifts of `f` along `p`, then it is left adjoint
to `f^*`. -/
theorem nonempty_adjunction_pushforwardFunctor_pullbackFunctor (f : C.Edge x y) (hf : f.edge ∈ E)
    (hl : HasCartesianLifts (opFunctor.map p) (opObjEquiv.symm f.edge))
    (h : ∀ {A : SSet.{u}} (u : A ⟶ (fiber p (C.δ 1 f.edge) : SSet))
      (v : A ⟶ (fiber p (C.δ 0 f.edge) : SSet)),
      IsPushforward p f.edge (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι) →
        IsPushforward π (covariantEdge hE hf) (u ≫ e _ ≫ (fiber π _).ι)
          (v ≫ e _ ≫ (fiber π _).ι)) :
    Nonempty (Bicategory.Adjunction (pushforwardFunctor hE π f hf) (pullbackFunctor hE π f)) := by
  obtain ⟨f, rfl, rfl⟩ := f
  have := quasicategory hE
  obtain ⟨L, hL⟩ := hl.exists_fiberMap_of_op
  obtain ⟨R, hR⟩ := CartesianFibration.exists_fiberMap p (Edge.mk' f)
  obtain ⟨adj⟩ := IsPushforward.nonempty_adjunction (L := ObjectProperty.homMk L)
    (R := ObjectProperty.homMk R) hL hR
  refine nonempty_adjunction_of_isPushforward adj (he _) (he _) ?_ ?_
    (isPushforward_pushforwardFunctor hE π _ hf) (isPushforward_pullbackFunctor hE π _)
  · exact (congrArg (fun t ↦ IsPushforward π t _ _) (spanEdge_forward_edge hE _ hf)).mpr
      (h (𝟙 _) L hL)
  · exact (congrArg (fun t ↦ IsPushforward π t _ _) (spanEdge_backward_edge hE _)).mpr
      (he' f R (𝟙 _) hR)

include he he' in
/-- If the functor `f_!` is given by the Cartesian lifts of `f` along the dual of `p`, then it is
right adjoint to `f^*`. -/
theorem nonempty_adjunction_pullbackFunctor_pushforwardFunctor (f : C.Edge x y) (hf : f.edge ∈ E)
    (hl : HasCartesianLifts (coCartesianDual.proj p) (opObjEquiv.symm f.edge))
    (h : ∀ {A : SSet.{u}} (u : A ⟶ (fiber p (C.δ 1 f.edge) : SSet))
      (v : A ⟶ (fiber p (C.δ 0 f.edge) : SSet)),
      IsPullbackFamily (coCartesianDual.proj p) (opObjEquiv.symm f.edge)
          (v ≫ coCartesianDual.fiberMap p _ ≫ (fiber _ _).ι)
          (u ≫ coCartesianDual.fiberMap p _ ≫ (fiber _ _).ι) →
        IsPushforward π (covariantEdge hE hf) (u ≫ e _ ≫ (fiber π _).ι)
          (v ≫ e _ ≫ (fiber π _).ι)) :
    Nonempty (Bicategory.Adjunction (pullbackFunctor hE π f) (pushforwardFunctor hE π f hf)) := by
  obtain ⟨f, rfl, rfl⟩ := f
  have := quasicategory hE
  let q := coCartesianDual.proj p
  let d : C.op.Edge (opObjEquiv.symm (C.δ 0 f)) (opObjEquiv.symm (C.δ 1 f)) :=
    .mk (opObjEquiv.symm f) (by rw [op_δ, Equiv.apply_symm_apply]; rfl)
      (by rw [op_δ, Equiv.apply_symm_apply]; rfl)
  -- The adjunction between the fibres of the dual fibration.
  obtain ⟨T⟩ := CoCartesianFibration.nonempty_coCartesianTransport q d
  obtain ⟨S, hS⟩ := HasCartesianLifts.exists_fiberMap (q := q) (e := d) hl
  let T' : (⟨(fiber q (opObjEquiv.symm (C.δ 0 f)) : SSet), inferInstance⟩ : QCat.{u}) ⟶
    ⟨(fiber q (opObjEquiv.symm (C.δ 1 f)) : SSet), inferInstance⟩ := ObjectProperty.homMk T.functor
  let S' : (⟨(fiber q (opObjEquiv.symm (C.δ 1 f)) : SSet), inferInstance⟩ : QCat.{u}) ⟶
    ⟨(fiber q (opObjEquiv.symm (C.δ 0 f)) : SSet), inferInstance⟩ := ObjectProperty.homMk S
  obtain ⟨adj⟩ := IsPushforward.nonempty_adjunction (L := T') (R := S') T.isPushforward hS
  have hm (c : C _⦋0⦌) : QCat.IsCategoricalEquivalence
      (X := ⟨(fiber p c : SSet), inferInstance⟩)
      (Y := ⟨(fiber q (opObjEquiv.symm c) : SSet), inferInstance⟩)
      (ObjectProperty.homMk (coCartesianDual.fiberMap p c)) :=
    unfurling.isCategoricalEquivalence_fiberMapOfEq _
  obtain ⟨m₀, hm₀⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 (hm (C.δ 0 f))
  obtain ⟨m₁, hm₁⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence _).1 (hm (C.δ 1 f))
  have hm₀' : coCartesianDual.fiberMap p (C.δ 0 f) = m₀.hom.hom :=
    congrArg (·.hom) hm₀.symm
  have hm₁' : coCartesianDual.fiberMap p (C.δ 1 f) = m₁.hom.hom :=
    congrArg (·.hom) hm₁.symm
  -- The pullback functor of `p` corresponds to the pushforward functor of the dual fibration.
  obtain ⟨R, hR⟩ := CartesianFibration.exists_fiberMap p (Edge.mk' f)
  let R' : (⟨(fiber p (C.δ 0 f) : SSet), inferInstance⟩ : QCat.{u}) ⟶
    ⟨(fiber p (C.δ 1 f) : SSet), inferInstance⟩ := ObjectProperty.homMk R
  have hRT : Nonempty (R' ≫ m₁.hom ≅ m₀.hom ≫ T') := by
    have h₁ := coCartesianDual.isPushforward_proj f (u := R) (v := 𝟙 _) hR
    have h₂ := T.isPushforward.precomp (coCartesianDual.fiberMap p (C.δ 0 f))
    rw [hm₀', hm₁'] at h₁
    rw [hm₀'] at h₂
    obtain ⟨_, hα⟩ := IsPushforward.exists_isEquivalence (e := d.edge)
      (t := opObjEquiv.symm (C.δ 1 f)) (u := m₀.hom.hom ≫ (fiber q _).ι)
      (v := (R' ≫ m₁.hom).hom) (w := (m₀.hom ≫ T').hom) h₁ h₂ d.tgt_eq
    exact QCat.nonempty_iso_of_isEquivalence
      (f := R' ≫ m₁.hom) (g := m₀.hom ≫ T') hα
  obtain ⟨i⟩ := hRT
  let adj' := TauCeti.adjunctionConjugateHom m₀ m₁ adj i
  -- Its right adjoint is given by the Cartesian lifts along the dual fibration.
  obtain ⟨_, hβ⟩ := QCat.exists_isEquivalence_of_iso
    (TauCeti.conjugateHomIso m₀ m₁ S')
  have hS' := (IsPullbackFamily.precomp hS m₁.hom.hom).of_isEquivalence
    (w' := (TauCeti.conjugateHom m₀ m₁ S' ≫ m₀.hom).hom) (w := (m₁.hom ≫ S').hom) d.src_eq hβ
  refine nonempty_adjunction_of_isPushforward adj' (he _) (he _) ?_ ?_
    (isPushforward_pullbackFunctor hE π _) (isPushforward_pushforwardFunctor hE π _ hf)
  · exact (congrArg (fun t ↦ IsPushforward π t _ _) (spanEdge_backward_edge hE _)).mpr
      (he' f R (𝟙 _) hR)
  · refine (congrArg (fun t ↦ IsPushforward π t _ _) (spanEdge_forward_edge hE _ hf)).mpr
      (h (𝟙 _) (TauCeti.conjugateHom m₀ m₁ S').hom ?_)
    change IsPullbackFamily _ _ (_ ≫ coCartesianDual.fiberMap p (C.δ 0 f) ≫ _)
      (𝟙 _ ≫ coCartesianDual.fiberMap p (C.δ 1 f) ≫ _)
    rw [hm₀', hm₁']
    exact hS'

end SSet.corr
