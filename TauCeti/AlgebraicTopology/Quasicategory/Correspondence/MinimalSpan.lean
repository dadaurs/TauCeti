/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SpanTransport

/-!
# The identity right leg in the space of spans

For the minimal geometric setup an ordinary family of arrows determines a
family of spans, with right leg constantly the identity. We characterize
the image on families with arbitrary simplicial parameters.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr.spanAnima

variable {C K L : SSet.{u}} {x y : C _⦋0⦌}

@[reassoc]
lemma left_upper : left ≫ upper.{u} ⦋1⦌ = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ upper_left)

@[reassoc]
lemma right_upper : right ≫ upper.{u} ⦋1⦌ = const (stdSimplex.obj₀Equiv.symm 0) := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl

/-- A family of spans is determined by its two legs. -/
lemma legs_ext {s t : shape.obj ⦋1⦌ ⊗ K ⟶ C} (hl : left ▷ K ≫ s = left ▷ K ≫ t)
    (hr : right ▷ K ≫ s = right ▷ K ≫ t) : s = t := by
  ext n w
  obtain ⟨z, k⟩ := w
  rcases joint_surjective z with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl n) ((u, k) : (Δ[1] ⊗ K).obj n)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr n) ((u, k) : (Δ[1] ⊗ K).obj n)

lemma upper_right_const {f : Δ[1] ⊗ K ⟶ C} (h : mappingSpace.HasEndpoints y x f) :
    right ▷ K ≫ upper ⦋1⦌ ▷ K ≫ f = const y := by
  rw [← comp_whiskerRight_assoc, right_upper]
  have w : (const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[1]) ▷ K =
      snd Δ[1] K ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) := by
    rw [comp_lift, comp_const, Category.comp_id]
    rfl
  rw [w, Category.assoc, h.1, comp_const]

lemma upper_family {f : Δ[1] ⊗ K ⟶ C} (h : mappingSpace.HasEndpoints y x f) :
    IsFamily (C.core.obj (op ⦋1⦌)) x y (upper ⦋1⦌ ▷ K ≫ f) := by
  have hx : lift (const (tip 0)) (𝟙 K) ≫ upper ⦋1⦌ ▷ K ≫ f = const x := by
    rw [lift_whiskerRight_assoc, const_comp]
    exact h.2
  have hy : lift (const (tip 1)) (𝟙 K) ≫ upper ⦋1⦌ ▷ K ≫ f = const y := by
    rw [lift_whiskerRight_assoc, const_comp]
    exact h.1
  refine ⟨(descOne_whiskerRight_iff _ _ _ _ _).2 ⟨hx, hy⟩, ?_, ?_⟩
  · intro k
    have hk := (lift (𝟙 Δ[1]) (const k) ≫= upper_right_const h)
    rw [lift_whiskerRight_assoc, Category.id_comp, comp_const] at hk
    rw [comp_lift_assoc, Category.comp_id, comp_const, hk, ← σ_zero_eq_yonedaEquiv_const]
    exact (Edge.edge_mem_core_iff _).2 (Edge.isEquivalence_id _)
  · intro z e
    rcases cases_vertex z with rfl | rfl | rfl
    · exact fixed_edge hx e
    · exact fixed_edge hy e
    · refine fixed_edge (x := y) ?_ e
      rw [lift_whiskerRight_assoc, const_comp]
      exact h.1

variable [Quasicategory C] (x y)

/-- Include arrows from y to x as spans from x to y with identity right leg. -/
noncomputable def inclusion :
    (C.mappingSpace y x : SSet) ⟶ spanAnima (C.core.obj (op ⦋1⦌)) x y :=
  (diagramAnima.homEquiv _ _ _).symm
    ⟨_, upper_family (mappingSpace.familyEquiv y x (𝟙 _)).property⟩

lemma homEquiv_comp_inclusion (g : K ⟶ (C.mappingSpace y x : SSet)) :
    (diagramAnima.homEquiv _ _ _ (g ≫ inclusion x y)).val =
      upper ⦋1⦌ ▷ K ≫ (mappingSpace.familyEquiv y x g).val := by
  rw [diagramAnima.homEquiv_comp, inclusion, Equiv.apply_symm_apply]
  change shape.obj ⦋1⦌ ◁ g ≫ upper ⦋1⦌ ▷ _ ≫ _ = _
  rw [whisker_exchange_assoc, ← mappingSpace.familyEquiv_comp, Category.comp_id]

lemma inclusion_right (g : K ⟶ (C.mappingSpace y x : SSet)) :
    right ▷ K ≫ (diagramAnima.homEquiv _ _ _ (g ≫ inclusion x y)).val = const y := by
  rw [homEquiv_comp_inclusion]
  exact upper_right_const (mappingSpace.familyEquiv y x g).property

lemma inclusion_left (g : K ⟶ (C.mappingSpace y x : SSet)) :
    left ▷ K ≫ (diagramAnima.homEquiv _ _ _ (g ≫ inclusion x y)).val =
      (mappingSpace.familyEquiv y x g).val := by
  rw [homEquiv_comp_inclusion, ← comp_whiskerRight_assoc, left_upper,
    id_whiskerRight, Category.id_comp]

instance : Mono (inclusion x y) where
  right_cancellation {K} f g h := by
    apply (mappingSpace.familyEquiv y x).injective
    apply Subtype.ext
    rw [← inclusion_left, ← inclusion_left x y g, h]

end SSet.corr.spanAnima
