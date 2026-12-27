/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction
public import TauCeti.AlgebraicTopology.Quasicategory.RelativeTerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Preservation
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Strict
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Limits of right Kan extensions

Let `S` be the full subcategory of a quasicategory `B` on a predicate, and `q : B ⟶ D` a diagram in
a quasicategory which is a right Kan extension of its restriction to `S`. If `q` and `q|S` have
limits, then a limit cone over `q` restricts to a limit cone over `q|S`
(`SSet.slice.IsLimit.isLimit_map_of_isRightKanExtension`), and a cone over `q` is a limit cone
exactly when its restriction to `S` is (`SSet.slice.isLimit_map_iff_of_isRightKanExtension`).

A limit cone over `q` is a right Kan extension of `q` along the inclusion of `B` in `Δ[0] ⋆ B`.
Being a right Kan extension along a full subcategory implies being terminal over the restrictions
in the functor quasicategory (`SSet.isTerminalVertexOver_pre_of_isLimit`). The latter condition is
closed under composition, and it determines a functor up to equivalence, so that a limit cone over
`q` is equivalent to the right Kan extension of `q|S` along the inclusion of `S` in `Δ[0] ⋆ B`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 4.3.2.7 and Proposition 4.3.2.8, for a base that is a
  point.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial

namespace SSet

variable {A B D : SSet.{u}}

namespace comma

section inl

variable {K : SSet.{u}} (i : A ⟶ B) (v : (Δ[0] : SSet.{u}) _⦋0⦌)

/-- The cone of the comma simplicial set of `A ⟶ B ⟶ Δ[0] ⋆ B` under the cone point is the join of
the projection to `B`. -/
lemma coneMap_comp_inr :
    coneMap (i ≫ join.inr Δ[0] B) ((join.inl Δ[0] B).app _ v) =
      join.map (𝟙 _) (π (i ≫ join.inr Δ[0] B) ((join.inl Δ[0] B).app _ v) ≫ i) := by
  have h : (const ((join.inl Δ[0] B).app _ v) : Δ[0] ⟶ _) = join.inl Δ[0] B := by
    rw [← const_comp, stdSimplex.isTerminalObj₀.hom_ext (const v) (𝟙 _), Category.id_comp]
  refine join.hom_ext_of_comp_π (join.hom_ext_stdSimplex ?_ ?_) ?_ ?_
  · rw [inl_coneMap_assoc, h, join.inl_π, join.inl_π]
  · rw [inr_coneMap_assoc, Category.assoc, join.inr_π, join.inr_π, comp_const, comp_const]
  · rw [inl_coneMap, h, join.inl_map, Category.id_comp]
  · rw [inr_coneMap, join.inr_map, Category.assoc]

/-- Every simplex of `A` has a unique cone in `Δ[0] ⋆ B` with cone point the cone point. -/
instance isIso_π_comp_inr : IsIso (π (i ≫ join.inr Δ[0] B) ((join.inl Δ[0] B).app _ v)) := by
  have h : (const ((join.inl Δ[0] B).app _ v) : Δ[0] ⟶ _) = join.inl Δ[0] B := by
    rw [← const_comp, stdSimplex.isTerminalObj₀.hom_ext (const v) (𝟙 _), Category.id_comp]
  obtain ⟨l, hl, hl'⟩ : ∃ l : A ⟶ comma (i ≫ join.inr Δ[0] B) ((join.inl Δ[0] B).app _ v),
      l ≫ π _ _ = 𝟙 A ∧ join.map (𝟙 _) l ≫ coneMap _ _ = join.map (𝟙 _) i :=
    ⟨lift (𝟙 A) (join.map (𝟙 _) i) ((join.inl_map _ _).trans ((Category.id_comp _).trans h.symm))
      (by rw [join.inr_map, Category.id_comp]), lift_π _ _ _ _, map_lift_coneMap _ _ _ _⟩
  refine ⟨l, hom_ext ?_ ?_, hl⟩
  · rw [Category.assoc, hl, Category.id_comp, Category.comp_id]
  · have := join.map_comp (𝟙 Δ[0]) (π (i ≫ join.inr Δ[0] B) ((join.inl Δ[0] B).app _ v)) (𝟙 _) l
    rw [Category.comp_id] at this
    rw [this, Category.assoc, hl', ← join.map_comp, Category.comp_id, join.map_id,
      Category.id_comp, coneMap_comp_inr]

end inl

/-- The coslices of `Δ[0] ⋆ B` under the vertices of `B` are those of `B`. -/
theorem _root_.SSet.coslice.isPullback_map_inr (b : B _⦋0⦌) :
    IsPullback (coslice.map (𝟙 _) (join.inr Δ[0] B) (by simp [const_comp]) :
        coslice (const b : Δ[0] ⟶ _) ⟶
          coslice (const ((join.inr Δ[0] B).app _ b) : Δ[0] ⟶ join Δ[0] B))
      (coslice.π _) (coslice.π _) (join.inr Δ[0] B) := by
  refine ⟨⟨coslice.map_π _ _ _⟩, ⟨?_⟩⟩
  have hb : const ((join.inr Δ[0] B).app _ b) ≫ join.π Δ[0] B =
      (const (stdSimplex.const 1 1 _) : Δ[0] ⟶ _) := by
    rw [← const_comp, Category.assoc, join.inr_π, comp_const]
  have key (s : PullbackCone (coslice.π (const ((join.inr Δ[0] B).app _ b) : Δ[0] ⟶ join Δ[0] B))
      (join.inr Δ[0] B)) :
      ∃ a : join Δ[0] s.pt ⟶ B, a ≫ join.inr Δ[0] B = (coslice.homEquiv s.fst).val := by
    refine join.exists_comp_inr_eq_iff.2 (join.hom_ext_stdSimplex ?_ ?_)
    · rw [← Category.assoc, (coslice.homEquiv s.fst).property, hb, comp_const]
    · rw [← Category.assoc, ← coslice.comp_π, s.condition, Category.assoc, join.inr_π, comp_const,
        comp_const]
  choose a ha using key
  refine PullbackCone.IsLimit.mk _ (fun s ↦ coslice.homEquiv.symm ⟨a s, ?_⟩) ?_ ?_ ?_
  · rw [← cancel_mono (join.inr Δ[0] B), Category.assoc, ha, (coslice.homEquiv s.fst).property,
      const_comp]
  · intro s
    apply coslice.hom_ext
    rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp, ha]
  · intro s
    rw [← cancel_mono (join.inr Δ[0] B), coslice.comp_π, Equiv.apply_symm_apply,
      Category.assoc, ha, ← coslice.comp_π, s.condition]
  · intro s m hm _
    apply coslice.hom_ext
    rw [← cancel_mono (join.inr Δ[0] B), Equiv.apply_symm_apply, ha,
      ← hm, coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp]

/-- The comma simplicial set of `A ⟶ B ⟶ Δ[0] ⋆ B` under a vertex of `B` is that of `A ⟶ B`. -/
noncomputable def compInrIso (i : A ⟶ B) (b : B _⦋0⦌) :
    comma i b ≅ comma (i ≫ join.inr Δ[0] B) ((join.inr Δ[0] B).app _ b) :=
  ((comma.isPullback i b).flip.paste_horiz (coslice.isPullback_map_inr b)).isoIsPullback _ _
    (comma.isPullback _ _).flip

@[reassoc (attr := simp)]
lemma compInrIso_hom_π (i : A ⟶ B) (b : B _⦋0⦌) :
    (compInrIso i b).hom ≫ π _ _ = π i b :=
  IsPullback.isoIsPullback_hom_snd ..

end comma

/-- The inclusion of `B` in `Δ[0] ⋆ B` lifts against boundary inclusions of positive dimension. -/
lemma hasLiftingProperty_boundary_join_inr (n : ℕ) :
    HasLiftingProperty ∂Δ[n + 1].ι (join.inr Δ[0] B) := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨l, rfl⟩ := join.exists_comp_inr_eq_iff.2 (stdSimplex.hom_ext (σ := b ≫ join.π _ _)
      (σ' := const (stdSimplex.const 1 1 _)) fun y ↦ by
    have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ := by
      rw [boundary_obj_eq_univ 0 (n + 1)]
      trivial
    have h := ConcreteCategory.congr_hom (congr_app
      (show t ≫ const _ = ∂Δ[n + 1].ι ≫ b ≫ join.π _ _ by
        rw [← reassoc_of% sq.w, join.inr_π]) _) ⟨y, hy⟩
    exact h.symm)
  exact ⟨⟨⟨l, by rw [← cancel_mono (join.inr Δ[0] B), Category.assoc, ← sq.w], rfl⟩⟩⟩

/-- A map all of whose pointwise cones along a monomorphism `i : A ⟶ B` are limit cones is terminal
over its restriction to `A`, as a vertex of `Fun(B, D)`. -/
theorem isTerminalVertexOver_pre_of_isLimit [Quasicategory B] [Quasicategory D] (i : A ⟶ B)
    [Mono i] {G : B ⟶ D} (hG : ∀ b, slice.IsLimit _ (comma.pointwiseCone i b G rfl)) :
    IsTerminalVertexOver ((pre i).app D) ((ihomObj₀Equiv B D).symm G) := by
  let S := Subcomplex.range i
  let e : A ⟶ S := Subcomplex.toRange i
  have he : e ≫ S.ι = i := Subcomplex.toRange_ι i
  have : IsIso ((pre e).app D) := ⟨(pre (inv e)).app D, by
    rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id, NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id, NatTrans.id_app]⟩
  have hS : IsTerminalVertexOver ((pre S.ι).app D) ((ihomObj₀Equiv B D).symm G) := by
    rw [isTerminalVertexOver_iff]
    refine fun n t b ht w ↦ exists_lift_pre_boundary (S := S) (G' := G) (fun x ↦ ?_) t ht b w
    have : IsIso (comma.map e he (b := x)) :=
      (MorphismProperty.isomorphisms SSet.{u}).of_isPullback (comma.isPullback_map e he)
        (MorphismProperty.isomorphisms.infer_property e)
    refine (slice.isLimit_map_iff_of_isIso (q := comma.π i x ≫ i ≫ G)
      (comma.map e he (b := x)) (𝟙 D) ?_ _).1 ?_
    · rw [Category.comp_id, comma.map_π_assoc, reassoc_of% he]
    · refine (hG x).of_val_eq ?_
      rw [slice.objEquiv_map_app_coe, comma.objEquiv_pointwiseCone_coe,
        comma.objEquiv_pointwiseCone_coe, Category.comp_id, comma.map_coneMap_assoc]
  have := hS.comp (isTerminalVertexOver_of_isIso ((pre e).app D) _)
  rwa [← NatTrans.comp_app, ← pre_map, he] at this

/-- The pointwise cones of `G` along a monomorphism `i` are limit cones as soon as `G` is terminal
over its restriction and the comma diagrams of the restriction have limits. -/
theorem isLimit_pointwiseCone_of_isTerminalVertexOver [Quasicategory B] [Quasicategory D]
    (i : A ⟶ B) [Mono i] {G : B ⟶ D}
    (hG : IsTerminalVertexOver ((pre i).app D) ((ihomObj₀Equiv B D).symm G))
    (hi : ∀ a : A _⦋0⦌, (monomorphisms SSet.{u}).rlp (comma.restrictIdVertex i a (i ≫ G)))
    (h : ∀ b ∉ Set.range (i.app (.op ⦋0⦌)), ∃ c, slice.IsLimit (comma.π i b ≫ i ≫ G) c)
    (b : B _⦋0⦌) : slice.IsLimit _ (comma.pointwiseCone i b G rfl) := by
  obtain ⟨G', hG', hlim⟩ := exists_forall_isLimit_pointwiseCone i (i ≫ G) hi h
  have hlim' (b) : slice.IsLimit _ (comma.pointwiseCone i b G' rfl) :=
    (hlim b).of_val_eq
      ((comma.objEquiv_pointwiseCone_coe ..).trans (comma.objEquiv_pointwiseCone_coe ..).symm)
  obtain ⟨e, he, -⟩ := hG.exists_edge_isEquivalence (isTerminalVertexOver_pre_of_isLimit i hlim')
    (by rw [pre_app_app_ihomObj₀Equiv_symm, pre_app_app_ihomObj₀Equiv_symm, hG'])
  obtain ⟨H, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective e
  have hp (F : B ⟶ D) : comma.pointwiseCone i b F rfl =
      (slice.map (𝟙 _) F (by simp) : slice (comma.π i b ≫ i) ⟶ _).app _ (comma.cone i b) := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [comma.objEquiv_pointwiseCone_coe, slice.objEquiv_map_app_coe, join.map_id,
      Category.id_comp, comma.objEquiv_cone_coe]
  rw [hp]
  refine (slice.isLimit_map_iff_of_pointwiseEquivalence H (fun k ↦ ?_) _ _ _).2 (hp G' ▸ hlim' b)
  have := (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).1 he k
  simpa only [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] using this

/-- The pointwise cones of `G : Δ[0] ⋆ B ⟶ D` at the cone point are the restrictions of the cone
`G`. -/
private lemma isLimit_pointwiseCone_inl_iff [Quasicategory D] (i : A ⟶ B)
    {k : A ⟶ join Δ[0] B} (hk : i ≫ join.inr Δ[0] B = k) (G : join Δ[0] B ⟶ D)
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    slice.IsLimit _ (comma.pointwiseCone k ((join.inl Δ[0] B).app _ v) G rfl) ↔
      slice.IsLimit (i ≫ join.inr Δ[0] B ≫ G) ((slice.map i (𝟙 D) (by rw [Category.comp_id])).app _
        (slice.objEquiv.symm ⟨G, rfl⟩)) := by
  subst hk
  let j := join.inr Δ[0] B
  rw [← slice.isLimit_map_iff_of_isIso (q := comma.π (i ≫ j) ((join.inl Δ[0] B).app _ v) ≫
    (i ≫ j) ≫ G) (comma.π (i ≫ j) ((join.inl Δ[0] B).app _ v)) (𝟙 D)
      (by rw [Category.comp_id, Category.assoc])]
  refine slice.isLimit_iff_of_val_eq ?_
  rw [comma.objEquiv_pointwiseCone_coe, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe,
    Category.comp_id, Category.comp_id, comma.coneMap_comp_inr, Equiv.apply_symm_apply,
    ← join.map_comp_assoc, Category.comp_id]

private lemma exists_eq_inl_or_inr (m : (join Δ[0] B : SSet.{u}) _⦋0⦌) :
    (∃ v, m = (join.inl Δ[0] B).app _ v) ∨ ∃ b, m = (join.inr Δ[0] B).app _ b := by
  by_cases hm : m ∈ (joinFiber (join.univ Δ[0] B).p 0).obj _
  · exact .inl ⟨_, (join.inl_app_univ_left_app m hm).symm⟩
  · exact .inr ⟨_, (join.inr_app_univ_right_app m
      ((notMem_joinFiber_zero_iff_mem_one _).1 hm)).symm⟩

/-- A limit cone over a diagram `B ⟶ D` is terminal over its restriction to `B`, as a vertex of
`Fun(Δ[0] ⋆ B, D)`. -/
theorem slice.IsLimit.isTerminalVertexOver [Quasicategory B] [Quasicategory D]
    {G : join Δ[0] B ⟶ D}
    (hG : slice.IsLimit (join.inr Δ[0] B ≫ G) (slice.objEquiv.symm ⟨G, rfl⟩)) :
    IsTerminalVertexOver ((pre (join.inr Δ[0] B)).app D) ((ihomObj₀Equiv _ D).symm G) := by
  refine isTerminalVertexOver_pre_of_isLimit _ fun m ↦ ?_
  obtain ⟨v, rfl⟩ | ⟨b, rfl⟩ := exists_eq_inl_or_inr m
  · exact (isLimit_pointwiseCone_inl_iff (𝟙 B) (Category.id_comp _) G v).2 (hG.of_val_eq (by
      rw [slice.objEquiv_map_app_coe, join.map_id, Category.id_comp, Category.comp_id]))
  · exact comma.isLimit_pointwiseCone_app _ b
      (fun n ↦ have := hasLiftingProperty_boundary_join_inr (B := B) n
        (comma.isPullback (join.inr Δ[0] B) _).hasLiftingProperty _) G

/-- **Limits of right Kan extensions.** Let `i : A ⟶ B` be the inclusion of a full
subcategory of a quasicategory and `q : B ⟶ D` a diagram in a quasicategory which is a right Kan
extension of its restriction to `A`. If this restriction has a limit, then every limit cone over `q`
restricts to a limit cone over it. The inclusions of full subcategories are the monomorphisms which
lift against the boundary inclusions of positive dimension. -/
theorem slice.IsLimit.isLimit_map_of_isRightKanExtension [Quasicategory B] [Quasicategory D]
    (i : A ⟶ B) [Mono i] (hi : ∀ n : ℕ, HasLiftingProperty ∂Δ[n + 1].ι i) {q : B ⟶ D}
    (hq : ∀ b, slice.IsLimit _ (comma.pointwiseCone i b q rfl))
    {c : (slice q) _⦋0⦌} (hc : slice.IsLimit q c)
    (h : ∃ d, slice.IsLimit (i ≫ q) d) :
    slice.IsLimit (i ≫ q)
      ((slice.map i (𝟙 D) (by rw [Category.comp_id])).app _ c) := by
  let j := join.inr Δ[0] B
  obtain ⟨⟨G, rfl⟩, rfl⟩ := slice.objEquiv.symm.surjective c
  have hj (n : ℕ) : HasLiftingProperty ∂Δ[n + 1].ι j := hasLiftingProperty_boundary_join_inr n
  -- `G` is a right Kan extension of `j ≫ G`, which is a right Kan extension of its restriction.
  have hG : IsTerminalVertexOver ((pre j).app D) ((ihomObj₀Equiv _ D).symm G) :=
    hc.isTerminalVertexOver
  have hG' : IsTerminalVertexOver ((pre (i ≫ j)).app D) ((ihomObj₀Equiv _ D).symm G) := by
    rw [pre_map, NatTrans.comp_app]
    refine hG.comp ?_
    rw [pre_app_app_ihomObj₀Equiv_symm]
    exact isTerminalVertexOver_pre_of_isLimit i hq
  obtain ⟨v⟩ : Nonempty ((Δ[0] : SSet.{u}) _⦋0⦌) := inferInstance
  refine (isLimit_pointwiseCone_inl_iff i rfl G v).1
    (isLimit_pointwiseCone_of_isTerminalVertexOver (i ≫ j) hG'
      (fun a ↦ comma.rlp_restrictIdVertex _ a (fun n ↦
        (comma.isPullback (i ≫ j) _).hasLiftingProperty _) _) (fun m _ ↦ ?_) _)
  obtain ⟨v, rfl⟩ | ⟨b, rfl⟩ := exists_eq_inl_or_inr m
  · exact (slice.exists_isLimit_iff_of_isIso (p := i ≫ j ≫ G) (comma.π (i ≫ j) _) (𝟙 D)
      (by rw [Category.comp_id, Category.assoc])).2 h
  · refine (slice.exists_isLimit_iff_of_isIso (p := comma.π i b ≫ i ≫ j ≫ G)
      (comma.compInrIso i b).inv (𝟙 D) ?_).2 ⟨_, hq b⟩
    rw [Category.comp_id, Iso.inv_comp_eq, comma.compInrIso_hom_π_assoc, Category.assoc]

/-- Let `i : A ⟶ B` be the inclusion of a full subcategory of a quasicategory and `q : B ⟶ D` a
diagram in a quasicategory which is a right Kan extension of its restriction to `A`. If `q` and its
restriction have limits, then a cone over `q` is a limit cone exactly when its restriction to `A`
is. -/
theorem slice.isLimit_map_iff_of_isRightKanExtension [Quasicategory B] [Quasicategory D]
    (i : A ⟶ B) [Mono i] (hi : ∀ n : ℕ, HasLiftingProperty ∂Δ[n + 1].ι i) {q : B ⟶ D}
    (hq : ∀ b, slice.IsLimit _ (comma.pointwiseCone i b q rfl))
    (h : ∃ c, slice.IsLimit q c)
    (h' : ∃ d, slice.IsLimit (i ≫ q) d) (c : (slice q) _⦋0⦌) :
    slice.IsLimit (i ≫ q)
      ((slice.map i (𝟙 D) (by rw [Category.comp_id])).app _ c) ↔
        slice.IsLimit q c := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.isLimit_map_of_isRightKanExtension i hi hq h'⟩
  obtain ⟨c', hc'⟩ := h
  obtain ⟨e⟩ := hc'.nonempty_edge c
  rw [hc'.isLimit_iff_isEquivalence_map_π e]
  have he := hc.isEquivalence (hc'.isLimit_map_of_isRightKanExtension i hi hq h') (e.map _)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (he.map (slice.π _))
  rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, slice.map_π,
    Category.comp_id]

end SSet
