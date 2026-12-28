/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

/-!
# Pointwise right Kan cones with a parameter

For a map `i : A ⟶ B` and a parameter simplicial set `D`, the comma shape under `(b, d)`
for `i × id` is the product of the comma shape under `b` and the coslice under `d`. If `D` is
a quasicategory, the inclusion of the first factor at the identity of `d` is left anodyne.
This identifies the pointwise limit conditions with the ones at each fixed parameter.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.comma

variable {A B D C : SSet.{u}} (i : A ⟶ B) (b : B _⦋0⦌) (d : D _⦋0⦌)

private noncomputable def projectLeft :
    comma (i ▷ D) (b, d) ⟶ comma i b :=
  lift (π _ _ ≫ fst _ _) (coneMap _ _ ≫ fst _ _)
    (by rw [inl_coneMap_assoc, const_mk_comp_fst])
    (by rw [inr_coneMap_assoc, whiskerRight_fst, Category.assoc])

private noncomputable def projectRight :
    comma (i ▷ D) (b, d) ⟶ coslice (const d : Δ[0] ⟶ D) :=
  coslice.homEquiv.symm ⟨coneMap _ _ ≫ snd _ _, by rw [inl_coneMap_assoc, const_mk_comp_snd]⟩

private noncomputable def pair :
    comma i b ⊗ coslice (const d : Δ[0] ⟶ D) ⟶ comma (i ▷ D) (b, d) :=
  lift (π i b ⊗ₘ coslice.π _)
    (CartesianMonoidalCategory.lift (join.map (𝟙 _) (fst _ _) ≫ coneMap i b)
      (coslice.homEquiv (snd _ _)).val)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, join.inl_map_assoc, Category.id_comp,
          inl_coneMap, const_mk_comp_fst]
      · rw [Category.assoc, lift_snd, (coslice.homEquiv _).property, const_mk_comp_snd])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · rw [Category.assoc, lift_snd, ← coslice.comp_π]
        simp)

private lemma pair_projectLeft :
    pair i b d ≫ projectLeft i b d = fst _ _ := by
  apply hom_ext
  · simp [pair, projectLeft]
  · rw [← Category.id_comp (𝟙 Δ[0]), join.map_comp, Category.id_comp, Category.assoc]
    simp [projectLeft, pair]

private lemma pair_projectRight :
    pair i b d ≫ projectRight i b d = snd _ _ := by
  apply coslice.hom_ext
  rw [coslice.homEquiv_comp_coe, projectRight, Equiv.apply_symm_apply]
  simp [pair]

private lemma lift_project_pair :
    CartesianMonoidalCategory.lift (projectLeft i b d) (projectRight i b d) ≫ pair i b d =
      𝟙 _ := by
  apply hom_ext
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [pair, projectLeft]
    · simp only [pair, Category.assoc, lift_π_assoc, tensorHom_snd, lift_snd_assoc,
        Category.id_comp]
      rw [coslice.comp_π, projectRight, Equiv.apply_symm_apply, inr_coneMap_assoc,
        whiskerRight_snd]
  · rw [← Category.id_comp (𝟙 Δ[0]), join.map_comp, Category.id_comp, Category.assoc,
      join.map_id, Category.id_comp, pair, map_lift_coneMap]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← join.map_comp_assoc, Category.id_comp, lift_fst,
        projectLeft, map_lift_coneMap]
    · rw [Category.assoc, lift_snd, ← coslice.homEquiv_comp_coe, lift_snd, projectRight,
        Equiv.apply_symm_apply]

/-- The comma simplicial set of a product with an identity, under a pair of vertices. -/
noncomputable def whiskerRightIso :
    comma i b ⊗ coslice (const d : Δ[0] ⟶ D) ≅ comma (i ▷ D) (b, d) where
  hom := pair i b d
  inv := CartesianMonoidalCategory.lift (projectLeft i b d) (projectRight i b d)
  hom_inv_id := by rw [comp_lift, pair_projectLeft, pair_projectRight, lift_fst_snd]
  inv_hom_id := lift_project_pair i b d

/-- The comparison carries the product of the projections to the comma projection. -/
@[reassoc (attr := simp)]
lemma whiskerRightIso_hom_π :
    (whiskerRightIso i b d).hom ≫ π _ _ = π i b ⊗ₘ coslice.π _ :=
  lift_π ..

/-- Restriction of the parameter to the identity at `d`. -/
noncomputable def atParameter : comma i b ⟶ comma (i ▷ D) (b, d) :=
  CartesianMonoidalCategory.lift (𝟙 _) (const (coslice.idVertex d)) ≫
    (whiskerRightIso i b d).hom

/-- The parameter of each object in the image is `d`. -/
@[reassoc (attr := simp)]
lemma atParameter_π :
    atParameter i b d ≫ π _ _ = CartesianMonoidalCategory.lift (π i b) (const d) := by
  rw [atParameter, Category.assoc, whiskerRightIso_hom_π, tensorHom_def,
    lift_whiskerRight_assoc, lift_whiskerLeft, Category.id_comp, const_comp, coslice.π_app_idVertex]

/-- The tautological cone at the identity of the parameter is constant in that parameter. -/
@[reassoc (attr := simp)]
lemma map_atParameter_coneMap :
    join.map (𝟙 _) (atParameter i b d) ≫ coneMap _ _ =
      CartesianMonoidalCategory.lift (coneMap i b) (const d) := by
  rw [atParameter, ← Category.id_comp (𝟙 Δ[0]), join.map_comp, Category.assoc]
  change _ ≫ join.map _ (pair i b d) ≫ _ = _
  rw [pair, map_lift_coneMap, comp_lift, ← join.map_comp_assoc, lift_fst, Category.id_comp,
    join.map_id, Category.id_comp, ← coslice.homEquiv_comp_coe, lift_snd,
    ← comp_const (stdSimplex.isTerminalObj₀.from (comma i b)) (coslice.idVertex d),
    coslice.homEquiv_comp_coe, coslice.const_idVertex, Equiv.apply_symm_apply, comp_const]

/-- The identity of a parameter is initial in its coslice, so restricting to this parameter
does not change the limit of a comma diagram. -/
theorem leftAnodyneExtensions_atParameter [Quasicategory D] :
    leftAnodyneExtensions (atParameter i b d) := by
  let K := comma i b
  let s := CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  have : IsIso s := by
    refine ⟨fst _ _, by simp [s], CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · simp [s]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have e : s ≫ K ◁ (const (coslice.idVertex d) : Δ[0] ⟶ _) =
      CartesianMonoidalCategory.lift (𝟙 K) (const (coslice.idVertex d)) := by simp [s]
  rw [atParameter, ← e]
  exact leftAnodyneExtensions.comp_mem _ _
    (leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _)
      ((coslice.isInitialVertex_idVertex d).leftAnodyneExtensions_const.whiskerLeft K))
    (leftAnodyneExtensions.of_isIso _)

/-- A right Kan cone along a product with the identity is limiting precisely when the
corresponding cone with the parameter held fixed is limiting. -/
theorem isLimit_pointwiseCone_whiskerRight_iff [Quasicategory C] [Quasicategory D]
    (G : B ⊗ D ⟶ C) :
    slice.IsLimit _ (pointwiseCone (i ▷ D) (b, d) G rfl) ↔
      slice.IsLimit _ (pointwiseCone i b
        (CartesianMonoidalCategory.lift (𝟙 B) (const d) ≫ G) rfl) := by
  have e : atParameter i b d ≫ (π _ _ ≫ i ▷ D ≫ G) ≫ 𝟙 C =
      π i b ≫ i ≫ CartesianMonoidalCategory.lift (𝟙 B) (const d) ≫ G := by
    simp [comp_lift_assoc]
  have h := (slice.map_mem_iff _ _ e).2 (slice.rlp_map_of_leftAnodyneExtensions _
    (leftAnodyneExtensions_atParameter i b d))
  rw [slice.isLimit_iff, ← isTerminalVertex_iff_of_rlp_monomorphisms h,
    ← slice.isLimit_iff]
  refine iff_of_eq (congrArg (slice.IsLimit _) ?_)
  apply slice.objEquiv.injective
  refine Subtype.ext ?_
  rw [slice.objEquiv_map_app_coe, objEquiv_pointwiseCone_coe, objEquiv_pointwiseCone_coe,
    Category.comp_id, map_atParameter_coneMap_assoc, comp_lift_assoc, Category.comp_id, comp_const]

end SSet.comma

namespace SSet

/-- Right Kan extension along a product with an identity can be tested parameter by parameter.
This condition allows arbitrary dependence of the family on the parameter. -/
theorem mem_rightKanExtensions_whiskerRight_iff {A B D C : SSet.{u}}
    [Quasicategory C] [Quasicategory D] {i : A ⟶ B} {G : B ⊗ D ⟶ C} :
    (ihomObj₀Equiv _ _).symm G ∈ (rightKanExtensions C (i ▷ D)).obj _ ↔
      ∀ d : D _⦋0⦌, (ihomObj₀Equiv _ _).symm (lift (𝟙 B) (const d) ≫ G) ∈
        (rightKanExtensions C i).obj _ := by
  simp only [mem_rightKanExtensions_iff]
  constructor
  · exact fun h d b ↦ (comma.isLimit_pointwiseCone_whiskerRight_iff i b d G).1 (h (b, d))
  · rintro h ⟨b, d⟩
    exact (comma.isLimit_pointwiseCone_whiskerRight_iff i b d G).2 (h d b)

end SSet
