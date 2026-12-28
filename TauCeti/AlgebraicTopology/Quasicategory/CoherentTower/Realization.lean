/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Basic

/-!
# Realizing compatible diagrams

In a graph of quasicategories, a family of functors out of a simplicial set lifts to the
quasicategory of sections if and only if there exists a natural equivalence along each
edge. This allows the input data to use equivalence edges instead of specified extensions
to the walking isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

open coherentIso

variable {K X : SSet.{u}}

/-- A coherent comparison between functors exists precisely when they are joined by
an equivalence in the functor quasicategory. -/
theorem exists_coherentPath_iff [Quasicategory X] (f g : K ⟶ X) :
    (∃ p : K ⟶ (ihom coherentIso).obj X,
      p ≫ evalAt x₀ X = f ∧ p ≫ evalAt x₁ X = g) ↔
    ∃ α : Edge ((ihomObj₀Equiv K X).symm f) ((ihomObj₀Equiv K X).symm g),
      α.IsEquivalence := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    let q := ihomSwapEquiv coherentIso K X p
    have h (x : coherentIso.{u} _⦋0⦌) :
        q.app _ x = (ihomObj₀Equiv K X).symm (p ≫ evalAt x X) := by
      apply (ihomObj₀Equiv K X).injective
      rw [Equiv.apply_symm_apply]
      exact ihomObj₀Equiv_ihomSwapEquiv_app p x
    refine ⟨(hom.map q).ofEq (h x₀) (h x₁), ?_⟩
    exact (Edge.isEquivalence_ofEq_iff _ _).mpr (invStructHom.map q).isEquivalence
  · rintro ⟨α, hα⟩
    obtain ⟨q, hq⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm α.edge)).mpr
      (by rw [Equiv.apply_symm_apply, Edge.isEquivalence_mk'_edge_iff]; exact hα)
    have he : (hom.map q).edge = α.edge := by
      simpa only [Edge.map_edge, yonedaEquiv_comp, yonedaEquiv_edgeInclusion,
        Equiv.apply_symm_apply] using congrArg yonedaEquiv hq
    refine ⟨ihomSwapEquiv K coherentIso X q, ?_, ?_⟩
    · rw [ihomSwapEquiv_evalAt, ← (hom.map q).src_eq, he, α.src_eq,
        Equiv.apply_symm_apply]
    · rw [ihomSwapEquiv_evalAt, ← (hom.map q).tgt_eq, he, α.tgt_eq,
        Equiv.apply_symm_apply]

namespace SectionDiagram

variable {V E : Type} (D : SectionDiagram.{u} V E)

/-- Exact lifting criterion for a family of vertex functors. -/
theorem exists_lift_iff [∀ i, Quasicategory (D.obj i)] (x : ∀ i, K ⟶ D.obj i) :
    (∃ f : K ⟶ D.sections, ∀ i, f ≫ D.ev i = x i) ↔
    ∀ e, ∃ α : Edge ((ihomObj₀Equiv K _).symm (x (D.tgt e)))
      ((ihomObj₀Equiv K _).symm (x (D.src e) ≫ D.map e)), α.IsEquivalence := by
  constructor
  · rintro ⟨f, h⟩ e
    apply (exists_coherentPath_iff _ _).mp
    exact ⟨f ≫ D.step e, by simp [h], by rw [Category.assoc, step_target, ← Category.assoc, h]⟩
  · intro h
    choose p h₀ h₁ using fun e ↦ (exists_coherentPath_iff _ _).mpr (h e)
    let F : D.Family K := ⟨x, p, h₀, h₁⟩
    exact ⟨F.lift, F.lift_ev⟩

end SectionDiagram

end SSet
