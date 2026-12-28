/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanTransport

/-!
# Deformation of spans to arrows

Contract the invertible right leg to its target by taking the maximum
of the edge coordinate and time, and transport the left leg along this
motion. The resulting homotopy preserves the subspace on which the right
leg is already the identity.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.spanAnima

variable {C K L : SSet.{u}} {x y : C _⦋0⦌}

private lemma max_zero (f : K ⟶ Δ[1]) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) f ≫ (stdSimplex.contractionLast 1).h = f := by
  ext ⟨⟨m⟩⟩ z i
  refine congrArg Fin.val ((stdSimplex.contractionLast_h_app_apply
    ((const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _ z) (f.app _ z) i).trans ?_)
  have h : (const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _ z i = 0 :=
    stdSimplex.const_app_apply _ z i
  rw [h]
  split
  · exact Eq.symm ‹_›
  · exact (Fin.eq_one_of_ne_zero _ ‹_›).symm

/-- Contraction of the right leg to its target. -/
noncomputable def shrink (r : Δ[1] ⊗ K ⟶ C) : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ C :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (stdSimplex.contractionLast 1).h)
    (snd _ _ ≫ fst _ _) ≫ r

lemma shrink_source (r : Δ[1] ⊗ K ⟶ C) :
    endpoint 0 (shrink r) = (β_ K Δ[1]).hom ≫ r := by
  rw [endpoint, shrink, comp_lift_assoc, comp_lift_assoc, lift_fst, lift_snd_assoc,
    max_zero, lift_snd_assoc, Category.id_comp, Category.id_comp]
  rfl

lemma shrink_target (r : Δ[1] ⊗ K ⟶ C) :
    endpoint 1 (shrink r) = fst _ _ ≫ endpoint 1 r := by
  rw [endpoint, shrink, comp_lift_assoc, comp_lift_assoc, lift_fst, lift_snd_assoc,
    lift_snd_assoc, Category.id_comp, Category.id_comp, endpoint, comp_lift_assoc,
    comp_const, Category.comp_id]
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, stdSimplex.lift_const_last_contractionLast_h]

lemma shrink_start (r : Δ[1] ⊗ K ⟶ C) : Δ[1] ◁ ι₀ ≫ shrink r = r := by
  rw [shrink, comp_lift_assoc, comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc,
    ι₀_snd, comp_const, lift_const_zero_eq_comp_ι₀, Category.assoc, Homotopy.h₀,
    Category.comp_id, whiskerLeft_snd_assoc, ι₀_fst, Category.comp_id, lift_fst_snd,
    Category.id_comp]

lemma shrink_end (r : Δ[1] ⊗ K ⟶ C) :
    Δ[1] ◁ ι₁ ≫ shrink r = snd _ _ ≫ endpoint 1 r := by
  rw [shrink, comp_lift_assoc, comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc,
    ι₁_snd, comp_const, lift_const_one_eq_comp_ι₁, Category.assoc, Homotopy.h₁, comp_const,
    whiskerLeft_snd_assoc, ι₁_fst, Category.comp_id, endpoint, comp_lift_assoc, comp_const,
    Category.comp_id]
  rfl

lemma shrink_precomp (r : Δ[1] ⊗ K ⟶ C) (g : L ⟶ K) :
    Δ[1] ◁ (g ▷ Δ[1]) ≫ shrink r = shrink (Δ[1] ◁ g ≫ r) := by
  ext n w
  rfl

lemma shrink_const (y : C _⦋0⦌) :
    shrink (const y : Δ[1] ⊗ K ⟶ C) = const y := comp_const _ _

lemma shrink_range {r : Δ[1] ⊗ K ⟶ C} (hr : Subcomplex.range r ≤ C.core) :
    Subcomplex.range (shrink r) ≤ C.core :=
  (Subfunctor.range_comp_le _ _).trans hr

variable [Quasicategory C]

/-- Deform an arbitrary parameterized minimal span, relative to both endpoints.
The right leg of the deformation is specified on the whole cylinder. -/
theorem exists_deformation {s : shape.obj ⦋1⦌ ⊗ K ⟶ C}
    (hs : IsFamily (C.core.obj (op ⦋1⦌)) x y s) :
    ∃ t : shape.obj ⦋1⦌ ⊗ (K ⊗ Δ[1]) ⟶ C, IsFamily (C.core.obj (op ⦋1⦌)) x y t ∧
      shape.obj ⦋1⦌ ◁ ι₀ ≫ t = s ∧ right ▷ _ ≫ t = shrink (right ▷ K ≫ s) := by
  obtain ⟨hx, hy⟩ := endpoints_iff.mp hs.fixed
  have hr := right_range hs
  obtain ⟨l, hl, hl₀, hl₁⟩ := transport _ _ (apex_eq s) hx hr
  obtain ⟨t, ht, ht'⟩ := exists_span (hl₀.trans (shrink_source _).symm)
  refine ⟨t, isFamily_of_right_range ?_ ?_ ?_, legs_ext ?_ ?_, ht'⟩
  · rwa [ht]
  · rw [ht', shrink_target, hy, comp_const]
  · rw [ht']
    exact shrink_range hr
  · rw [← whisker_exchange_assoc, ht, hl]
  · rw [← whisker_exchange_assoc, ht', shrink_start]

end SSet.corr.spanAnima
