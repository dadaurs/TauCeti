/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.Linearization
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Detecting an isomorphism after linearization

A semilinear map of diagrams of algebras over a base change gives an
isomorphism from the diagram of scalar extensions as soon as the squares
of underlying rings are pushouts. This applies, in particular, to systems
of maps between finite-level envelope diagrams.
-/

public section

open CategoryTheory

universe u

namespace CommAlgCat

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {C : Type*} [Category* C] {X : C ⥤ CommAlgCat.{u} A} {Y : C ⥤ CommAlgCat.{u} B}
  (a : X ⟶ Y ⋙ restrictScalars (algebraMap A B))

theorem isIso_diagramLinearization_app (i : C)
    (h : IsPushout (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A (X.obj i))) (CommRingCat.ofHom (algebraMap B (Y.obj i)))
      (CommRingCat.ofHom (a.app i).hom.toRingHom)) :
    IsIso ((diagramLinearization a).app i) := by
  let s := CommRingCat.isPushout_tensorProduct A B (X.obj i)
  let t := (diagramLinearization a).app i
  let g := CommRingCat.ofHom t.hom.toRingHom
  let j := h.desc _ _ s.w
  have hl : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ g =
      CommRingCat.ofHom (algebraMap B (Y.obj i)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact t.hom.commutes b
  have hr : CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ g =
      CommRingCat.ofHom (a.app i).hom.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (diagramLinearization_tmul a i 1 x).trans (one_smul B _)
  have hj : IsIso g := by
    refine ⟨j, ?_, ?_⟩
    · apply s.hom_ext
      · erw [← Category.assoc, hl, Category.comp_id]
        exact h.inl_desc _ _ _
      · erw [← Category.assoc, hr, Category.comp_id]
        exact h.inr_desc _ _ _
    · apply h.hom_ext
      · rw [← Category.assoc, show CommRingCat.ofHom (algebraMap B (Y.obj i)) ≫ j = _
          from h.inl_desc _ _ s.w, Category.comp_id]
        exact hl
      · rw [← Category.assoc, show CommRingCat.ofHom (a.app i).hom.toRingHom ≫ j = _
          from h.inr_desc _ _ s.w, Category.comp_id]
        exact hr
  exact (isoMk (AlgEquiv.ofBijective t.hom (ConcreteCategory.bijective_of_isIso g))).isIso_hom

/-- An objectwise pushout computes ordinary base change as a diagram. -/
theorem isIso_diagramLinearization
    (h : ∀ i, IsPushout (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A (X.obj i))) (CommRingCat.ofHom (algebraMap B (Y.obj i)))
      (CommRingCat.ofHom (a.app i).hom.toRingHom)) :
    IsIso (diagramLinearization a) := by
  have : ∀ i, IsIso ((diagramLinearization a).app i) :=
    fun i ↦ isIso_diagramLinearization_app a i (h i)
  exact NatIso.isIso_of_isIso_app _

end CommAlgCat
