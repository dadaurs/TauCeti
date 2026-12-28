/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpan
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramContraction

/-!
# Gluing and detecting families with invertible right leg

The two legs in an invertible family of spans can be treated as families
of arrows with common source. The minimal setup requires exactly that
the entire right leg family land in the core. When that family is
constant at y, the span comes from a unique family of arrows out of y.
-/

@[expose] public section

universe u

open CategoryTheory BraidedCategory MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.spanAnima

variable {C K L : SSet.{u}} {x y : C _⦋0⦌}

/-- The vertex i of a family of arrows. -/
def endpoint (i : Fin 2) (f : Δ[1] ⊗ K ⟶ C) : K ⟶ C :=
  lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ f

lemma endpoint_precomp (i : Fin 2) (g : L ⟶ K) (f : Δ[1] ⊗ K ⟶ C) :
    endpoint i (Δ[1] ◁ g ≫ f) = g ≫ endpoint i f := by
  rw [endpoint, endpoint, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
    comp_const, Category.comp_id]

lemma endpoint_postcomp (i : Fin 2) (f : Δ[1] ⊗ K ⟶ C) (g : C ⟶ L) :
    endpoint i (f ≫ g) = endpoint i f ≫ g := (Category.assoc _ _ _).symm

lemma face_endpoint (i : Fin 2) (f : Δ[1] ⊗ K ⟶ C) :
    stdSimplex.δ i ▷ K ≫ f = snd _ _ ≫ endpoint i.rev f := by
  rw [endpoint, comp_lift_assoc, comp_const, Category.comp_id]
  fin_cases i
  · erw [stdSimplex.δ_zero_eq_const]
    rfl
  · erw [stdSimplex.δ_one_eq_const]
    rfl

variable {s : shape.obj ⦋1⦌ ⊗ K ⟶ C}

lemma apex_eq (s : shape.obj ⦋1⦌ ⊗ K ⟶ C) :
    endpoint 0 (left ▷ K ≫ s) = endpoint 0 (right ▷ K ≫ s) := by
  simp only [endpoint, lift_whiskerRight_assoc, const_comp]
  rfl

lemma endpoints_iff :
    boundary.descOne (tip 0) (tip 1) ▷ K ≫ s = fst _ _ ≫ boundary.descOne x y ↔
    endpoint 1 (left ▷ K ≫ s) = const x ∧ endpoint 1 (right ▷ K ≫ s) = const y := by
  rw [descOne_whiskerRight_iff]
  simp only [endpoint, lift_whiskerRight_assoc, const_comp]
  rfl

/-- Glue two families of arrows at a common source. -/
lemma exists_span {l r : Δ[1] ⊗ K ⟶ C} (h : endpoint 0 l = endpoint 0 r) :
    ∃ s : shape.obj ⦋1⦌ ⊗ K ⟶ C, left ▷ K ≫ s = l ∧ right ▷ K ≫ s = r := by
  have w : stdSimplex.δ 1 ≫ curry ((β_ K _).hom ≫ l) =
      stdSimplex.δ 1 ≫ curry ((β_ K _).hom ≫ r) := by
    rw [← curry_natural_left, ← curry_natural_left,
      braiding_naturality_right_assoc, braiding_naturality_right_assoc,
      face_endpoint, face_endpoint]
    change curry (_ ≫ _ ≫ endpoint 0 l) = curry (_ ≫ _ ≫ endpoint 0 r)
    rw [h]
  obtain ⟨t, ht, hu⟩ := exists_diagram w
  refine ⟨(β_ _ _).hom ≫ uncurry t, ?_, ?_⟩
  · rw [braiding_naturality_left_assoc, ← uncurry_natural_left, ht, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  · rw [braiding_naturality_left_assoc, ← uncurry_natural_left, hu, uncurry_curry,
      SymmetricCategory.symmetry_assoc]

/-- The entire right family is a diagram of equivalences. -/
lemma right_range [Quasicategory C] (hs : IsFamily (C.core.obj (op ⦋1⦌)) x y s) :
    Subcomplex.range (right ▷ K ≫ s) ≤ C.core := by
  rw [range_le_core_iff]
  rintro ⟨a, k⟩
  apply hs.invertible_pair (right.app _ a) k
  let f := lift (𝟙 _) (const (K.δ 1 k)) ≫ s
  have h : Subcomplex.range (right ≫ f) ≤ C.core :=
    (range_le_core_iff_isEquivalence_yonedaEquiv _).2
      ((Edge.edge_mem_core_iff _).1 (hs.objects _))
  exact (range_le_core_iff _).1 h a

lemma isFamily_of_right_range
    (hx : endpoint 1 (left ▷ K ≫ s) = const x)
    (hy : endpoint 1 (right ▷ K ≫ s) = const y)
    (hr : Subcomplex.range (right ▷ K ≫ s) ≤ C.core) :
    IsFamily (C.core.obj (op ⦋1⦌)) x y s := by
  have hf := endpoints_iff.mpr ⟨hx, hy⟩
  refine ⟨hf, ?_, ?_⟩
  · intro k
    have hg := (Subfunctor.range_comp_le (lift (𝟙 Δ[1]) (const k)) _).trans hr
    rw [lift_whiskerRight_assoc, Category.id_comp] at hg
    rw [comp_lift_assoc, Category.comp_id, comp_const]
    exact (Edge.edge_mem_core_iff _).2
      ((range_le_core_iff_isEquivalence_yonedaEquiv _).1 hg)
  · intro z e
    obtain ⟨h₀, h₁⟩ := (descOne_whiskerRight_iff _ _ _ _ _).1 hf
    rcases cases_vertex z with rfl | rfl | rfl
    · exact fixed_edge h₀ e
    · exact fixed_edge h₁ e
    · have hg := (Subfunctor.range_comp_le
        (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) _).trans hr
      rw [lift_whiskerRight_assoc, const_comp] at hg
      exact (range_le_core_iff _).1 hg e

/-- The strict image is detected by the whole right leg, also over non-Kan parameters. -/
theorem exists_inclusion_iff [Quasicategory C]
    (g : K ⟶ spanAnima (C.core.obj (op ⦋1⦌)) x y) :
    (∃ f : K ⟶ C.mappingSpace y x, f ≫ inclusion x y = g) ↔
      right ▷ K ≫ (diagramAnima.homEquiv _ _ _ g).val = const y := by
  refine ⟨by rintro ⟨f, rfl⟩; exact inclusion_right _ _ _, fun h ↦ ?_⟩
  let q := diagramAnima.homEquiv _ _ _ g
  have hl : mappingSpace.HasEndpoints y x (left ▷ K ≫ q.val) := by
    refine ⟨?_, (endpoints_iff.mp q.property.fixed).1⟩
    change endpoint 0 _ = _
    rw [apex_eq, show right ▷ K ≫ q.val = const y from h, endpoint, comp_const]
  let f := (mappingSpace.familyEquiv y x).symm ⟨_, hl⟩
  refine ⟨f, (diagramAnima.homEquiv _ _ _).injective (Subtype.ext (legs_ext ?_ ?_))⟩
  · rw [inclusion_left, show f = _ from rfl, Equiv.apply_symm_apply]
  · rw [inclusion_right, h]

end SSet.corr.spanAnima
