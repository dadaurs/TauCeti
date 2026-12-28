/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.CoconeLift
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable

/-!
# Detecting equivalences on generators

When a family generates under κ-filtered colimits, the spaces of maps out
of the family jointly detect equivalences. First a test at every term of
a presentation of the target gives a section in the homotopy category.
The section passes the same test, so it has a section in turn.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} [Quasicategory C] {y z w : C _⦋0⦌}

private lemma isIso_restrictionClass_congr {A B : SSet.{u}} {p : B ⟶ C} {q r : A ⟶ C}
    {i j : A ⟶ B} (h : i = j) {hi : i ≫ p = q} {hj : j ≫ p = r} {x : C _⦋0⦌} :
    IsIso (slice.restrictionClass _ hi x) ↔ IsIso (slice.restrictionClass _ hj x) := by
  subst q r j
  rfl

private lemma isIso_restrictionClass_comp_iff {T : Δ[2] ⟶ C} {f g : Δ[1] ⟶ C}
    {i i' : Fin 3} (hi : stdSimplex.δ i ≫ T = f) (hi' : stdSimplex.δ i' ≫ T = g)
    {j j' : Fin 2} (h : stdSimplex.δ j ≫ stdSimplex.δ i =
      stdSimplex.{u}.δ j' ≫ stdSimplex.δ i') (x : C _⦋0⦌) :
    IsIso (slice.restrictionClass _ hi x ≫ slice.restrictionClass (stdSimplex.δ j) rfl x) ↔
      IsIso (slice.restrictionClass _ hi' x ≫ slice.restrictionClass (stdSimplex.δ j') rfl x) := by
  subst f g
  rw [slice.restrictionClass_comp, slice.restrictionClass_comp]
  exact isIso_restrictionClass_congr h

private lemma isIso_restrictionClass_src (f : Δ[1] ⟶ C) (x : C _⦋0⦌) :
    IsIso (slice.restrictionClass (p := f) (stdSimplex.δ (1 : Fin 2)) rfl x) := by
  refine slice.isIso_restrictionClass_of_leftAnodyneExtensions _ ?_ _ _
  rw [CosimplicialObject.δ, SimplexCategory.δ_one_eq_const]
  exact leftAnodyneExtensions_zero 0

/-- In a triangle, if postcomposition with the second edge is invertible
on maps from a vertex, postcomposition with the first edge is invertible
there exactly when postcomposition with the long edge is. -/
theorem Edge.CompStruct.isIso_restrictionClass_iff {e : Edge y z} {f : Edge z w} {g : Edge y w}
    (s : e.CompStruct f g) (x : C _⦋0⦌)
    (hf : IsIso (slice.restrictionClass (p := yonedaEquiv.symm f.edge)
      (stdSimplex.δ (0 : Fin 2)) rfl x)) :
    IsIso (slice.restrictionClass (p := yonedaEquiv.symm e.edge)
      (stdSimplex.δ (0 : Fin 2)) rfl x) ↔
    IsIso (slice.restrictionClass (p := yonedaEquiv.symm g.edge)
      (stdSimplex.δ (0 : Fin 2)) rfl x) := by
  let T := yonedaEquiv.symm s.simplex
  have h₀ : stdSimplex.δ 0 ≫ T = yonedaEquiv.symm f.edge := by
    rw [show T = _ from rfl, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]
  have h₁ : stdSimplex.δ 1 ≫ T = yonedaEquiv.symm g.edge := by
    rw [show T = _ from rfl, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
  have h₂ : stdSimplex.δ 2 ≫ T = yonedaEquiv.symm e.edge := by
    rw [show T = _ from rfl, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
  have := slice.isIso_restrictionClass_of_leftAnodyneExtensions _
    leftAnodyneExtensions.δ_two_one h₁ x
  have := isIso_restrictionClass_src (yonedaEquiv.symm e.edge) x
  have := isIso_restrictionClass_src (yonedaEquiv.symm f.edge) x
  have := isIso_restrictionClass_src (yonedaEquiv.symm g.edge) x
  have hleft := isIso_restrictionClass_comp_iff h₁ h₂
    (j := 1) (j' := 1) stdSimplex.δ_comp_δ_self x
  have hmid := isIso_restrictionClass_comp_iff h₂ h₀
    (j := 0) (j' := 1) (stdSimplex.δ_comp_δ (i := 0) (j := 1) (by decide)) x
  have hright := isIso_restrictionClass_comp_iff h₀ h₁
    (j := 0) (j' := 0) stdSimplex.δ_comp_δ_self x
  have hi : IsIso (slice.restrictionClass _ h₂ x) :=
    (isIso_comp_right_iff _ _).1 (hleft.1 inferInstance)
  rw [isIso_comp_left_iff, isIso_comp_right_iff] at hmid
  rw [isIso_comp_right_iff, isIso_comp_left_iff] at hright
  exact hmid.trans hright

/-- A colimit can be realized at any prescribed vertex isomorphic to the
apex in the homotopy category. -/
theorem coslice.IsColimit.exists_of_iso {K : SSet.{u}} {p : K ⟶ C}
    {a : (coslice p) _⦋0⦌} (ha : IsColimit p a)
    (i : mk ((π p).app _ a) ≅ mk z) :
    ∃ c : (coslice p) _⦋0⦌, IsColimit p c ∧ (π p).app _ c = z := by
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 ⟨i⟩
  have hδ : leftAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
    rw [CosimplicialObject.δ, SimplexCategory.δ_one_eq_const]
    exact leftAnodyneExtensions_zero 0
  have := hδ.hasLiftingProperty (π p)
  have sq : CommSq (yonedaEquiv.symm a) (stdSimplex.δ 1) (π p) (yonedaEquiv.symm e.edge) :=
    ⟨by rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_comp]⟩
  have h : (coslice p).δ 1 (yonedaEquiv sq.lift) = a := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, sq.fac_left]
  let f : Edge a ((coslice p).δ 0 (yonedaEquiv sq.lift)) := ⟨yonedaEquiv sq.lift, h, rfl⟩
  have hf : (π p).app _ (yonedaEquiv sq.lift) = e.edge := by
    rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨_, (ha.isColimit_iff_isEquivalence_map_π f).2
    ((Edge.isEquivalence_iff_of_edge_eq (e := f.map (π p)) (e' := e) hf).2 he), ?_⟩
  rw [δ_naturality_apply, hf, e.tgt_eq]

namespace GeneratesUnderCardinalFilteredColimits

variable {κ : Cardinal.{w}} {S : Set (C _⦋0⦌)} (hS : GeneratesUnderCardinalFilteredColimits S κ)
include hS

/-- Testing on the generators gives a section by presenting the target. -/
theorem isSplitEpi_of_isIso_restrictionClass (e : Edge y z)
    (h : ∀ x ∈ S, IsIso (slice.restrictionClass (p := yonedaEquiv.symm e.edge)
      (stdSimplex.δ (0 : Fin 2)) rfl x)) : IsSplitEpi (homMk e) := by
  obtain ⟨K, _, _, p, hp, a, ha, ⟨i⟩⟩ :=
    (generatesUnderCardinalFilteredColimits_iff _ _).1 hS z
  obtain ⟨c, hc, hz⟩ := ha.exists_of_iso i.symm
  subst z
  exact hc.isSplitEpi_of_isIso_restrictionClass e fun k ↦ h _ (hp k)

/-- Spaces of maps out of a generating family jointly detect equivalences.
No compactness of the generators is needed. -/
theorem isEquivalence_of_isIso_restrictionClass (e : Edge y z)
    (h : ∀ x ∈ S, IsIso (slice.restrictionClass (p := yonedaEquiv.symm e.edge)
      (stdSimplex.δ (0 : Fin 2)) rfl x)) : e.IsEquivalence := by
  have := hS.isSplitEpi_of_isIso_restrictionClass e h
  obtain ⟨f, hf⟩ := homMk_surjective (section_ (homMk e))
  obtain ⟨s⟩ := (homMk_comp_homMk_eq_iff f e (Edge.id z)).1
    (by rw [hf, IsSplitEpi.id, homMk_id])
  have h' : IsSplitEpi (homMk f) := by
    refine hS.isSplitEpi_of_isIso_restrictionClass f fun x hx ↦ ?_
    apply (s.isIso_restrictionClass_iff x (h x hx)).2
    apply (slice.rlp_map_iff_forall_isIso_restrictionClass _ _).1
    exact (Edge.isEquivalence_iff_rlp_slice_map _).1 (Edge.isEquivalence_id z)
  rw [hf] at h'
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  exact ⟨section_ (homMk e), by
    apply (cancel_epi (section_ (homMk e))).1
    rw [← Category.assoc, IsSplitEpi.id, Category.id_comp, Category.comp_id], IsSplitEpi.id _⟩

end GeneratesUnderCardinalFilteredColimits

end SSet
