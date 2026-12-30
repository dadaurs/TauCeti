/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CoCartesianArrows
public import TauCeti.AlgebraicTopology.Quasicategory.Slice.ToEdge
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalRestriction
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Slice.ConstantFamily
import TauCeti.AlgebraicTopology.Quasicategory.VertexReplacement

/-!
# Diagrams of arrows over a coCartesian arrow

Let `p : X ⟶ S` be a coCartesian fibration over a strict Segal simplicial set, and let `g : X ⟶ E`
be a strict compact embedding. For an edge `e` of `S`, the functor `g` sends coCartesian arrows
over `e` to arrows of `E`. We prove that a diagram of arrows of `E` over the image of a coCartesian
arrow `A` lifts strictly to a diagram of coCartesian arrows over `A`, as soon as each of its
vertices lifts.
-/

public section

universe w u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial

namespace SSet

variable {X S E : SSet.{u}} {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t} {g : X ⟶ E}
  {κ : Cardinal.{w}}

variable (p e g) in
/-- The functor from the coCartesian arrows over `A` to the arrows of `E` over the image of `A`. -/
noncomputable def coCartesianArrows.toArrowOver (A : (coCartesianArrows p e : SSet) _⦋0⦌) :
    slice (const A : Δ[0] ⟶ coCartesianArrows p e) ⟶
      slice (const ((toArrow p e g).app _ A) : Δ[0] ⟶ (ihom Δ[1]).obj E) :=
  slice.map (𝟙 _) (toArrow p e g) (by rw [const_comp, Category.id_comp])

lemma coCartesianArrows.toArrowOver_π (A : (coCartesianArrows p e : SSet) _⦋0⦌) :
    toArrowOver p e g A ≫ slice.π _ = slice.π _ ≫ toArrow p e g := by
  rw [toArrowOver, slice.map_π]

lemma coCartesianArrows.toArrowOver_toEdge (A : (coCartesianArrows p e : SSet) _⦋0⦌)
    (w : (slice (const A : Δ[0] ⟶ coCartesianArrows p e)) _⦋0⦌) :
    (slice.toEdge ((toArrowOver p e g A).app _ w)).edge =
      (toArrow p e g).app _ (slice.toEdge w).edge := by
  rw [toArrowOver, slice.toEdge_map_app_edge]

lemma coCartesianArrows.homEquiv_comp_toArrowOver_coe {A : (coCartesianArrows p e : SSet) _⦋0⦌}
    {Z : SSet.{u}} (f : Z ⟶ slice (const A : Δ[0] ⟶ coCartesianArrows p e)) :
    (slice.homEquiv (f ≫ toArrowOver p e g A)).val = (slice.homEquiv f).val ≫ toArrow p e g := by
  rw [toArrowOver, slice.homEquiv_comp_map_coe, join.map_id, Category.id_comp]

open coCartesianArrows

/-- **Strict lifts of diagrams of arrows.** Let `g : X ⟶ E` be a strict compact embedding and `A` a
coCartesian arrow. A diagram of arrows of `E` over `g A` lifts to a diagram of coCartesian arrows
over `A` if its vertices do. -/
theorem IsStrictCompactEmbedding.exists_lift_toArrowOver [CoCartesianFibration p] [S.IsStrictSegal]
    (hg : IsStrictCompactEmbedding κ p g) {A : (coCartesianArrows p e : SSet) _⦋0⦌} {K : SSet.{u}}
    (D : K ⟶ slice (const ((toArrow p e g).app _ A) : Δ[0] ⟶ (ihom Δ[1]).obj E))
    (v : K _⦋0⦌ → (slice (const A : Δ[0] ⟶ coCartesianArrows p e)) _⦋0⦌)
    (h : ∀ k, D.app _ k = (toArrowOver p e g A).app _ (v k)) :
    ∃ D' : K ⟶ slice (const A : Δ[0] ⟶ coCartesianArrows p e),
      D' ≫ toArrowOver p e g A = D ∧ ∀ k, D'.app _ k = v k := by
  let j : (Functor.const SimplexCategoryᵒᵖ).obj (K _⦋0⦌) ⟶ K := points id
  have : Mono j := mono_points Function.injective_id
  let d₀ : (Functor.const SimplexCategoryᵒᵖ).obj (K _⦋0⦌) ⟶
    slice (const A : Δ[0] ⟶ coCartesianArrows p e) := points v
  have hj (k : K _⦋0⦌) : j.app _ k = k := points_app_zero id k
  have hd₀ : d₀ ≫ toArrowOver p e g A = j ≫ D := hom_ext_of_const fun k ↦ by
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hj, h]
    exact congrArg _ (points_app_zero v k)
  let a := (coCartesianLifts.homEquiv (slice.homEquiv d₀).val).val
  let b := uncurry (slice.homEquiv D).val
  -- Every vertex of the cocone over `K` is a vertex of the cocone over the vertices of `K`.
  have hz (z : (join K Δ[0]) _⦋0⦌) : ∃ z', (join.map j (𝟙 Δ[0])).app _ z' = z := by
    obtain ⟨k, rfl⟩ | ⟨y, rfl⟩ := join.exists_eq_inl_or_inr z
    · refine ⟨(join.inl _ _).app _ k, ?_⟩
      rw [← NatTrans.comp_app_apply, join.inl_map, NatTrans.comp_app_apply, hj]
    · refine ⟨(join.inr _ _).app _ y, ?_⟩
      rw [← NatTrans.comp_app_apply, join.inr_map, Category.id_comp]
  have hab : a ≫ g = Δ[1] ◁ join.map j (𝟙 Δ[0]) ≫ b := by
    rw [← uncurry_comp_toArrow, ← homEquiv_comp_toArrowOver_coe, hd₀, slice.homEquiv_comp_coe,
      uncurry_natural_left]
  have : Mono (Δ[1] ◁ join.map j (𝟙 Δ[0])) := by
    have : Mono (join.map j (𝟙 Δ[0])) := inferInstance
    refine ⟨fun a b h ↦ ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa using h =≫ fst _ _
    · rw [← cancel_mono (join.map j (𝟙 Δ[0]))]
      simpa using h =≫ snd _ _
  obtain ⟨l, hl, hl'⟩ := hg.exists_lift (Δ[1] ◁ join.map j (𝟙 Δ[0])) hab (by
    rintro ⟨d, z⟩
    obtain ⟨z', rfl⟩ := hz z
    exact ⟨a.app _ (d, z'), congrArg (fun f ↦ f.app (op ⦋0⦌) (d, z')) hab⟩)
  have hap : a ≫ p = fst _ _ ≫ yonedaEquiv.symm e.edge := (coCartesianLifts.homEquiv _).property.1
  have hlp : l ≫ p = fst _ _ ≫ yonedaEquiv.symm e.edge := by
    refine join.eq_fst_comp_of_isStrictSegal ?_ fun k ↦ ?_
    · have : join.inr K Δ[0] = join.inr _ _ ≫ join.map j (𝟙 _) := by
        rw [join.inr_map, Category.id_comp]
      rw [this, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hl, hap, whiskerLeft_fst_assoc]
    · have : join.map (const k : Δ[0] ⟶ K) (𝟙 Δ[0]) =
          join.map (const k : Δ[0] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (K _⦋0⦌)) (𝟙 _) ≫
            join.map j (𝟙 _) := by
        rw [← join.map_comp, Category.id_comp, const_comp, hj]
      rw [this, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hl, hap, whiskerLeft_fst_assoc]
  let m : join K Δ[0] ⟶ (coCartesianArrows p e : SSet) := coCartesianLifts.homEquiv.symm
    ⟨l, hlp, by
      intro z x y f
      obtain ⟨z', rfl⟩ := hz z
      have := (coCartesianLifts.homEquiv (slice.homEquiv d₀).val).property.2 z' f
      have h' : lift (𝟙 _) (const ((join.map j (𝟙 Δ[0])).app _ z')) ≫ l =
          lift (𝟙 Δ[1]) (const z') ≫ a := by
        rw [← hl, lift_whiskerLeft_assoc, const_comp]
      rwa [h']⟩
  have hm : join.map j (𝟙 _) ≫ m = (slice.homEquiv d₀).val := by
    apply coCartesianLifts.homEquiv.injective
    apply Subtype.ext
    rw [coCartesianLifts.homEquiv_comp_coe, Equiv.apply_symm_apply, hl]
  have hmr : join.inr _ _ ≫ m = const A := by
    rw [← (slice.homEquiv d₀).property, ← hm, join.inr_map_assoc, Category.id_comp]
  refine ⟨slice.homEquiv.symm ⟨m, hmr⟩, ?_, fun k ↦ ?_⟩
  · apply slice.homEquiv.injective
    apply Subtype.ext
    apply uncurry_injective
    rw [homEquiv_comp_toArrowOver_coe, Equiv.apply_symm_apply, uncurry_comp_toArrow,
      Equiv.apply_symm_apply, hl']
  · have : j ≫ slice.homEquiv.symm ⟨m, hmr⟩ = d₀ := by
      apply slice.homEquiv.injective
      apply Subtype.ext
      rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hm]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌)) k
    rw [NatTrans.comp_app_apply, hj] at this
    exact this.trans (points_app_zero v k)

end SSet
