/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.OverEdge
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RightComparison
public import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# The two models of mapping spaces over an edge of the base

Let `p : X ⟶ S` be a map of simplicial sets and `e : p x ⟶ p y` an edge of `S`. The comparison
`Hom^R_X(x, y) ⟶ Hom_X(x, y)` of the right mapping space with the two-sided one restricts to a
comparison `Hom^R_X(x, y)_e ⟶ Hom_X(x, y)_e` of the spaces of maps lying over `e`. If `X` is a
quasicategory and `S` is a quasicategory satisfying the strict Segal condition, for instance the
nerve of a category, then the mapping spaces of `S` are discrete. So the spaces of maps lying over
`e` are unions of connected components, and the restricted comparison is a weak homotopy
equivalence.

## Main definitions

* `SSet.rightMappingSpaceOver.toMappingSpaceOver`: the comparison
  `Hom^R_X(x, y)_e ⟶ Hom_X(x, y)_e`.

## Main results

* `SSet.mappingSpace.hom_ext_of_isStrictSegal`: maps to a mapping space of a strict Segal
  simplicial set are determined by their values on vertices.
* `SSet.rightMappingSpaceOver.isWeakHomotopyEquivalence_toMappingSpaceOver`: the comparison is a
  weak homotopy equivalence.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Opposite
  Simplicial

universe u

namespace SSet

variable {X S : SSet.{u}}

/-! ### Mapping spaces of strict Segal simplicial sets -/

section IsStrictSegal

variable [S.IsStrictSegal] {a b : S _⦋0⦌} {Z : SSet.{u}}

/-- Families `Δ[1] ⊗ Z ⟶ S` of edges from `a` to `b` of a strict Segal simplicial set agree if they
agree on the edges `Δ[1] ⊗ {z}`. -/
private lemma hom_ext_cylinder {f g : Δ[1] ⊗ Z ⟶ S}
    (h₁ : stdSimplex.δ 1 ▷ Z ≫ f = stdSimplex.δ 1 ▷ Z ≫ g)
    (h₀ : stdSimplex.δ 0 ▷ Z ≫ f = stdSimplex.δ 0 ▷ Z ≫ g)
    (h : ∀ z : Z _⦋0⦌, f.app _ (yonedaEquiv (𝟙 Δ[1]), Z.σ 0 z) =
      g.app _ (yonedaEquiv (𝟙 Δ[1]), Z.σ 0 z)) : f = g := by
  refine IsStrictSegal.hom_ext fun ⟨α, ζ⟩ ↦ ?_
  -- On a constant edge of `Δ[1]` the families agree by assumption.
  have key {i : Fin 2} (hi : stdSimplex.δ i ▷ Z ≫ f = stdSimplex.δ i ▷ Z ≫ g) {n : ℕ}
      (ξ : (Δ[0] : SSet.{u}) _⦋n⦌) (ζ : Z _⦋n⦌) :
      f.app _ ((stdSimplex.δ i).app _ ξ, ζ) = g.app _ ((stdSimplex.δ i).app _ ξ, ζ) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋n⦌))
      ((ξ, ζ) : (Δ[0] ⊗ Z : SSet.{u}) _⦋n⦌)
  have hα : α = (stdSimplex.δ 1).app _ (stdSimplex.const 0 0 _) ∨
      α = (stdSimplex.δ 0).app _ (stdSimplex.const 0 0 _) ∨ α = yonedaEquiv (𝟙 Δ[1]) := by
    have hm : α 0 ≤ α 1 := stdSimplex.monotone_apply α (Fin.zero_le _)
    rcases Fin.exists_fin_two.1 ⟨α 0, rfl⟩ with h | h <;>
      rcases Fin.exists_fin_two.1 ⟨α 1, rfl⟩ with h' | h'
    · exact Or.inl (stdSimplex.ext _ _ fun j ↦ by fin_cases j; exacts [h, h'])
    · exact Or.inr (Or.inr (stdSimplex.ext _ _ fun j ↦ by fin_cases j; exacts [h, h']))
    · simp_all
    · exact Or.inr (Or.inl (stdSimplex.ext _ _ fun j ↦ by fin_cases j; exacts [h, h']))
  obtain rfl | rfl | rfl := hα
  · exact key h₁ _ ζ
  · exact key h₀ _ ζ
  · -- The edge `(0 ⟶ 1, ζ)` is the long edge of the triangle with short edges `(0 ⟶ 1, z₀)`
    -- and `(1, ζ)`.
    let w : (Δ[1] ⊗ Z : SSet.{u}) _⦋2⦌ := ((Δ[1] : SSet.{u}).σ 1 (yonedaEquiv (𝟙 Δ[1])), Z.σ 0 ζ)
    have hw : f.app _ w = g.app _ w := by
      refine IsStrictSegal.ext_of_δ_zero_of_δ_last ?_ ?_
      · have e : (Δ[1] ⊗ Z : SSet.{u}).δ 0 w =
            ((stdSimplex.δ 0).app _ (stdSimplex.const 0 0 _), ζ) :=
          Prod.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl)
            (δ_comp_σ_self_apply (S := Z) 0 ζ)
        rw [← δ_naturality_apply, ← δ_naturality_apply, e, key h₀]
      · have e : (Δ[1] ⊗ Z : SSet.{u}).δ (Fin.last 2) w =
            (yonedaEquiv (𝟙 Δ[1]), Z.σ 0 (Z.δ 1 ζ)) :=
          Prod.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by simp) _)
        rw [← δ_naturality_apply, ← δ_naturality_apply, e, h]
    have h₁ : (Δ[1] ⊗ Z : SSet.{u}).δ 1 w = (yonedaEquiv (𝟙 Δ[1]), ζ) :=
      Prod.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl)
        (δ_comp_σ_succ_apply (S := Z) 0 ζ)
    rw [← h₁, δ_naturality_apply, δ_naturality_apply, hw]

/-- Maps to a mapping space of a strict Segal simplicial set, such as the nerve of a category, are
determined by their values on vertices. -/
theorem mappingSpace.hom_ext_of_isStrictSegal {φ ψ : Z ⟶ (S.mappingSpace a b : SSet.{u})}
    (h : ∀ z : Z _⦋0⦌, φ.app _ z = ψ.app _ z) : φ = ψ := by
  rw [← cancel_mono (S.mappingSpace a b).ι]
  refine uncurry_injective (hom_ext_cylinder (by simp) (by simp) fun z ↦ ?_)
  -- The edge attached to the vertex `φ z` is the restriction of the family to `Δ[1] ⊗ {z}`.
  have key (χ : Z ⟶ (S.mappingSpace a b : SSet.{u})) :
      (uncurry (χ ≫ (S.mappingSpace a b).ι)).app _ (yonedaEquiv (𝟙 Δ[1]), Z.σ 0 z) =
        yonedaEquiv (ihomObj₀Equiv _ S (χ.app _ z).val) := by
    have e : (yonedaEquiv (𝟙 Δ[1]), Z.σ 0 z) =
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (const z)).app _
          (yonedaEquiv (𝟙 _)) := (lift_id_const_app_one z _).symm
    have e' := ihomObj₀Equiv_app (χ ≫ (S.mappingSpace a b).ι) z
    rw [NatTrans.comp_app_apply, Subfunctor.ι_app, TypeCat.ofHom_apply] at e'
    rw [e, e', ← NatTrans.comp_app_apply, ← yonedaEquiv_comp, Category.id_comp]
  rw [key, key, h]

/-- The mapping spaces of a strict Segal simplicial set are discrete: vertices in the same connected
component are equal. -/
theorem mappingSpace.eq_of_π₀_mk_eq_of_isStrictSegal {v w : (S.mappingSpace a b : SSet.{u}) _⦋0⦌}
    (h : π₀.mk v = π₀.mk w) : v = w := by
  obtain ⟨s, rfl⟩ := (rightMappingSpace.bijective_toMappingSpace_app_zero (X := S)).2 v
  obtain ⟨t, rfl⟩ := (rightMappingSpace.bijective_toMappingSpace_app_zero (X := S)).2 w
  have h' : π₀.mk s = π₀.mk t :=
    (rightMappingSpace.bijective_mapπ₀_toMappingSpace a b).1 (by simpa using h)
  -- The right mapping space is the discrete simplicial set of edges.
  have := congrArg (homConstEquiv _ _ (rightMappingSpace.constEdgeIso a b).inv) h'
  rw [homConstEquiv_apply_mk, homConstEquiv_apply_mk] at this
  rw [rightMappingSpace.obj₀Equiv.injective
    ((rightMappingSpace.constEdgeIso_inv_app_zero s).symm.trans
      (this.trans (rightMappingSpace.constEdgeIso_inv_app_zero t)))]

end IsStrictSegal

/-! ### The comparison over an edge -/

section comparison

variable {p : X ⟶ S} {x y : X _⦋0⦌} (e : Edge (p.app _ x) (p.app _ y)) {σ : Δ[1] ⟶ S}
  (hσ : yonedaEquiv σ = e.edge)

include hσ in
/-- A family of maps from `x` to `y` lies over `e` exactly when its image in the mapping space of
the base is constant at `e`. -/
lemma mappingSpace.range_comp_ι_le_mappingSpaceOver_iff {Z : SSet.{u}}
    (φ : Z ⟶ (X.mappingSpace x y : SSet.{u})) :
    Subcomplex.range (φ ≫ (X.mappingSpace x y).ι) ≤ mappingSpaceOver p σ x y ↔
      φ ≫ mappingSpace.map x y p = const (mappingSpace.obj₀Equiv.symm e) := by
  have hc : (const (mappingSpace.obj₀Equiv.symm e) :
      Z ⟶ (S.mappingSpace _ _ : SSet.{u})) ≫ (S.mappingSpace _ _).ι = curry (fst _ _ ≫ σ) := by
    rw [const_comp, ← const_ihomObj₀Equiv_symm, ← yonedaEquiv.symm_apply_apply σ, hσ]
    exact congrArg const (obj₀Equiv_symm_apply_coe _)
  rw [range_le_mappingSpaceOver_iff, ← cancel_mono (S.mappingSpace _ _).ι, hc, Category.assoc,
    mappingSpace.map_ι, ← Category.assoc, eq_curry_iff, uncurry_natural_right]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by simp, by simp⟩, h⟩⟩

namespace rightMappingSpaceOver

/-- The image in the right mapping space of the base of the maps lying over `e` is constant. -/
@[reassoc]
lemma ι_comp_map : (rightMappingSpaceOver p e).ι ≫ rightMappingSpace.map x y p =
    const (rightMappingSpace.obj₀Equiv.symm e) := by
  rw [rightMappingSpaceOver_eq_fiber]
  exact fiber.ι_comp _ _

/-- The comparison `Hom^R_X(x, y)_e ⟶ Hom_X(x, y)_e` of the two models of the space of maps lying
over `e`, the restriction of `SSet.rightMappingSpace.toMappingSpace`. -/
noncomputable def toMappingSpaceOver :
    (rightMappingSpaceOver p e : SSet.{u}) ⟶ (mappingSpaceOver p σ x y : SSet.{u}) :=
  Subcomplex.lift (((rightMappingSpaceOver p e).ι ≫ rightMappingSpace.toMappingSpace x y) ≫
    (X.mappingSpace x y).ι) ((mappingSpace.range_comp_ι_le_mappingSpaceOver_iff e hσ _).2 (by
      rw [Category.assoc, rightMappingSpace.toMappingSpace_comp_map, ι_comp_map_assoc,
        const_comp]
      exact congrArg const (mappingSpace.obj₀Equiv.injective (by simp))))

@[reassoc (attr := simp)]
lemma toMappingSpaceOver_ι :
    toMappingSpaceOver e hσ ≫ (mappingSpaceOver p σ x y).ι =
      (rightMappingSpaceOver p e).ι ≫ rightMappingSpace.toMappingSpace x y ≫
        (X.mappingSpace x y).ι := by
  rw [toMappingSpaceOver, Subcomplex.lift_ι, Category.assoc]

/-- A homotopy stays in the connected component of its final value. -/
private lemma π₀_mk_homotopy {K Y : SSet.{u}} {a b : K ⟶ Y} (H : Homotopy a b)
    (v : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : π₀.mk (H.h.app _ v) = π₀.mk (b.app _ v.1) := by
  obtain ⟨k, ε⟩ := v
  have hε : (k, ε) = ι₀.app _ k ∨ (k, ε) = ι₁.app _ k := by
    rcases Fin.exists_fin_two.1 ⟨ε 0, rfl⟩ with h | h
    · exact Or.inl (Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ by
        obtain rfl : j = 0 := Fin.eq_zero j; exact h))
    · exact Or.inr (Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ by
        obtain rfl : j = 0 := Fin.eq_zero j; exact h))
  rcases hε with h | h
  · have : H.h.app _ (k, ε) = a.app _ k := by rw [h, ← NatTrans.comp_app_apply, H.h₀]
    rw [this]
    exact π₀.sound (H.component k)
  · rw [h, ← NatTrans.comp_app_apply, H.h₁]
    rfl

/-- Connected vertices of a mapping space lie over the same edge of a strict Segal base. -/
private lemma obj₀Equiv_map_eq_of_π₀_mk_eq [S.IsStrictSegal]
    {s t : (X.mappingSpace x y : SSet.{u}) _⦋0⦌} (h : π₀.mk s = π₀.mk t) :
    (mappingSpace.obj₀Equiv s).map p = (mappingSpace.obj₀Equiv t).map p := by
  rw [← mappingSpace.obj₀Equiv_map_app, ← mappingSpace.obj₀Equiv_map_app]
  exact congrArg _ (mappingSpace.eq_of_π₀_mk_eq_of_isStrictSegal
    (by simpa using congrArg (mapπ₀ (mappingSpace.map x y p)) h))

/-- The comparison of the two models of mapping spaces over an edge has a homotopy inverse when the
base satisfies the strict Segal condition. -/
theorem exists_homotopy_inverse_toMappingSpaceOver [X.Quasicategory] [S.IsStrictSegal] :
    ∃ g : (mappingSpaceOver p σ x y : SSet.{u}) ⟶ (rightMappingSpaceOver p e : SSet.{u}),
      Nonempty (Homotopy (toMappingSpaceOver e hσ ≫ g) (𝟙 _)) ∧
        Nonempty (Homotopy (g ≫ toMappingSpaceOver e hσ) (𝟙 _)) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse
    (rightMappingSpace.toMappingSpace x y)).1 inferInstance
  let i := (rightMappingSpaceOver p e).ι
  let j := Subcomplex.homOfLE (mappingSpaceOver_le p σ x y)
  have hj : j ≫ (X.mappingSpace x y).ι = (mappingSpaceOver p σ x y).ι := Subcomplex.homOfLE_ι _
  -- The vertices of the two spaces lie over `e`.
  have hj' (k : (mappingSpaceOver p σ x y : SSet.{u}) _⦋0⦌) :
      (mappingSpace.obj₀Equiv (j.app _ k)).map p = e := by
    have h := (mappingSpace.range_comp_ι_le_mappingSpaceOver_iff e hσ j).1
      (by rw [hj]; exact (Subfunctor.range_ι _).le)
    rw [← mappingSpace.obj₀Equiv_map_app, ← NatTrans.comp_app_apply, h, const_app]
    simp [SimplexCategory.const_eq_id]
  have hi (k : (rightMappingSpaceOver p e : SSet.{u}) _⦋0⦌) :
      (rightMappingSpace.obj₀Equiv (i.app _ k)).map p = e := (mem_obj₀_iff e _).1 k.property
  -- The homotopy inverse and the homotopies restrict to these spaces.
  let G : (mappingSpaceOver p σ x y : SSet.{u}) ⟶ (rightMappingSpaceOver p e : SSet.{u}) :=
    Subcomplex.lift (j ≫ g) ((range_le_iff _ _).2 fun k ↦ by
      have h : π₀.mk ((rightMappingSpace.toMappingSpace x y).app _ (g.app _ (j.app _ k))) =
          π₀.mk (j.app _ k) := π₀.sound (H₂.component (j.app _ k))
      rw [NatTrans.comp_app_apply, ← rightMappingSpace.obj₀Equiv_toMappingSpace_app,
        obj₀Equiv_map_eq_of_π₀_mk_eq h, hj'])
  have hG : G ≫ i = j ≫ g := Subcomplex.lift_ι _ _
  let T := toMappingSpaceOver e hσ
  have hT : T ≫ j = i ≫ rightMappingSpace.toMappingSpace x y := by
    rw [← cancel_mono (X.mappingSpace x y).ι, Category.assoc, hj, toMappingSpaceOver_ι,
      Category.assoc]
  refine ⟨G, ⟨?_⟩, ⟨?_⟩⟩
  · refine Homotopy.mk' (Subcomplex.lift (i ▷ Δ[1] ≫ H₁.h) ((range_le_iff _ _).2 fun k ↦ ?_)) ?_ ?_
    · rw [← rightMappingSpace.obj₀Equiv_toMappingSpace_app,
        obj₀Equiv_map_eq_of_π₀_mk_eq (t := (rightMappingSpace.toMappingSpace x y).app _
          (i.app _ k.1)) ?_, rightMappingSpace.obj₀Equiv_toMappingSpace_app, hi]
      exact congrArg (mapπ₀ (rightMappingSpace.toMappingSpace x y))
        (π₀_mk_homotopy H₁ ((i ▷ Δ[1]).app _ k))
    · rw [← cancel_mono i, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, H₁.h₀,
        Category.assoc, hG, reassoc_of% hT]
    · rw [← cancel_mono i, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, H₁.h₁,
        Category.comp_id, Category.id_comp]
  · refine Homotopy.mk' (Subcomplex.lift ((j ▷ Δ[1] ≫ H₂.h) ≫ (X.mappingSpace x y).ι)
      ((mappingSpace.range_comp_ι_le_mappingSpaceOver_iff e hσ _).2
        (mappingSpace.hom_ext_of_isStrictSegal fun k ↦ mappingSpace.obj₀Equiv.injective ?_)))
      ?_ ?_
    · rw [NatTrans.comp_app_apply, mappingSpace.obj₀Equiv_map_app, NatTrans.comp_app_apply,
        obj₀Equiv_map_eq_of_π₀_mk_eq (π₀_mk_homotopy H₂ ((j ▷ Δ[1]).app _ k)), const_app]
      refine (hj' k.1).trans ?_
      simp [SimplexCategory.const_eq_id]
    · rw [← cancel_mono (mappingSpaceOver p σ x y).ι, Category.assoc, Subcomplex.lift_ι,
        Category.assoc, ι₀_comp_assoc, reassoc_of% H₂.h₀, Category.assoc, toMappingSpaceOver_ι,
        reassoc_of% hG]
    · rw [← cancel_mono (mappingSpaceOver p σ x y).ι, Category.assoc, Subcomplex.lift_ι,
        Category.assoc, ι₁_comp_assoc, reassoc_of% H₂.h₁, Category.id_comp, hj]

/-- **The comparison of the two models of mapping spaces over an edge is a weak homotopy
equivalence** when the base satisfies the strict Segal condition, for instance for the nerve of a
category. -/
theorem isWeakHomotopyEquivalence_toMappingSpaceOver [X.Quasicategory] [S.IsStrictSegal] :
    IsWeakHomotopyEquivalence (toMappingSpaceOver e hσ) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := exists_homotopy_inverse_toMappingSpaceOver e hσ
  exact .of_homotopy _ H₁ H₂

end rightMappingSpaceOver

end comparison

end SSet
