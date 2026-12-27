/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Morphism
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Functoriality
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PullbackEquivalence

/-!
# Pullbacks of tuples along maps which change one component

Let `f : Y ⟶ Z` be a map of finite tuples of objects of a quasicategory `C` which lies over an
isomorphism of finite pointed sets and has all its components in a geometric setup `E`. If
`g : X ⟶ Z` is a map of tuples such that every component of `X` maps to at most one component of
`Z`, the pullback of `f` along `g` is computed by pullbacks in `C`
(`SSet.tuple.exists_isPullbackSquare_of_injective`): the component at `i` of the pullback is
`X_i ×_{Z_j} Y_j` if `X_i` maps to `Z_j`, and `X_i` otherwise.

The general case, in which `X_i` maps to several `Z_j`, is reduced to this one in
`TauCeti.AlgebraicTopology.Quasicategory.Tuple.GeometricSetup`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace SSet

variable {C K : SSet.{u}}

/-- The cone point of `Δ[0] ⋆ K`. -/
abbrev conePoint : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private lemma exists_eq_const (f : Δ[0] ⟶ C) : ∃ z, f = const z :=
  ⟨yonedaEquiv f, by rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩

lemma slice.edge_eq_app_mixed {q : K ⟶ C} (c : (slice q) _⦋0⦌) (k : K _⦋0⦌) :
    (slice.edge c k).edge = (slice.objEquiv c).val.app _ (join.mixed conePoint k) := by
  rw [slice.edge_edge, join.mixed, ← yonedaEquiv_comp, Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (yonedaEquiv.symm conePoint) (𝟙 _), yonedaEquiv_symm_zero]

/-- A cone over a point is a limit cone exactly when its leg is an equivalence. -/
lemma isLimitCone_iff_of_point [Quasicategory C] (c : join Δ[0] Δ[0] ⟶ C) (k : Δ[0] _⦋0⦌) :
    IsLimitCone c ↔ (Edge.mk' (c.app _ (join.mixed conePoint k))).IsEquivalence := by
  rw [IsLimitCone, slice.isLimit_iff_isEquivalence_edge _ k]
  refine Edge.isEquivalence_iff_of_edge_eq ?_
  rw [slice.edge_eq_app_mixed, Equiv.apply_symm_apply, Edge.mk'_edge]

/-- A cone over a cospan `x ⟶ z ⟵ y` whose edge `y ⟶ z` is an equivalence is a limit cone exactly
when its leg at `x` is an equivalence. -/
lemma isLimitCone_iff_of_isEquivalence [Quasicategory C] (c : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hc : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ join.inr _ _ ≫ c))).IsEquivalence) :
    IsLimitCone c ↔
      (Edge.mk' (c.app _ (join.mixed conePoint (horn.const 0 2 0 _)))).IsEquivalence := by
  rw [IsLimitCone, slice.isLimit_iff_isEquivalence_edge_of_isEquivalence _ hc]
  refine Edge.isEquivalence_iff_of_edge_eq ?_
  rw [slice.edge_eq_app_mixed, Equiv.apply_symm_apply, Edge.mk'_edge]

lemma isLimitCone_coneIso_hom_comp_iff (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsLimitCone (square.coneIso.hom ≫ σ) ↔ IsPullbackSquare σ :=
  (isPullbackSquare_iff_isLimit (square.cospan_def σ)).symm

lemma square.edgeFst_zero_eq_app_mixed (σ : Δ[1] ⊗ Δ[1] ⟶ C) : (square.edgeFst σ 0).edge =
    (square.coneIso.hom ≫ σ).app _ (join.mixed conePoint (horn.const 0 2 0 _)) := by
  rw [← square.edge_cone_horn_const_zero, slice.edge_eq_app_mixed, square.objEquiv_cone]

lemma square.edgeSnd_zero_eq_app_mixed (σ : Δ[1] ⊗ Δ[1] ⟶ C) : (square.edgeSnd σ 0).edge =
    (square.coneIso.hom ≫ σ).app _ (join.mixed conePoint (horn.const 0 2 1 _)) := by
  rw [← square.leg_horn_const_one_edge (square.objEquiv_cone σ), slice.leg_edge,
    yonedaEquiv_symm_zero, square.objEquiv_cone, join.mixed, ← yonedaEquiv_comp, Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (yonedaEquiv.symm conePoint) (𝟙 _), yonedaEquiv_symm_zero]

lemma horn₂₂.δ_zero_yonedaEquiv_ι₀₂ : (Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv ι₀₂) =
    horn.const 0 2 2 (.op ⦋0⦌) := by
  refine Subtype.ext ?_
  ext t
  fin_cases t
  rfl

lemma horn₂₂.δ_zero_yonedaEquiv_ι₁₂ : (Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv ι₁₂) =
    horn.const 0 2 2 (.op ⦋0⦌) := by
  refine Subtype.ext ?_
  ext t
  fin_cases t
  rfl

lemma horn₂₂.const_ne : (horn.const 0 2 0 _ : (Λ[2, 2] : SSet.{u}) _⦋0⦌) ≠ horn.const 0 2 1 _ := by
  intro h
  have := congrArg (fun v ↦ v.val 0) h
  exact absurd this (by decide)

namespace tuple

open finPointedOp

lemma isValid_iff {k : finPointedOp.{u} _⦋0⦌} {a : ℕ} :
    IsValid k a ↔ edgeAct (Edge.id k).edge a = a := by
  rw [Edge.id_edge]

lemma eq_of_edgeAct_eq {e : finPointedOp.{u} _⦋1⦌} (he : (Edge.mk' e).IsEquivalence) {a a' : ℕ}
    (ha : IsValid (finPointedOp.δ 0 e) a) (ha' : IsValid (finPointedOp.δ 0 e) a')
    (h : edgeAct e a = edgeAct e a') : a = a' := by
  rw [isValid_iff] at ha ha'
  rw [← ha, ← ha', ← edgeAct_edgeAct he.invStruct.invHomId, ← edgeAct_edgeAct he.invStruct.invHomId,
    Edge.mk'_edge, h]

lemma exists_isValid_edgeAct_eq {e : finPointedOp.{u} _⦋1⦌} (he : (Edge.mk' e).IsEquivalence)
    {a : ℕ} (ha : IsValid (finPointedOp.δ 1 e) a) :
    ∃ b, IsValid (finPointedOp.δ 0 e) b ∧ edgeAct e b = a := by
  rw [isValid_iff] at ha
  refine ⟨_, isValid_iff.2 (edgeAct_id_edgeAct he.invStruct.inv a), ?_⟩
  exact (edgeAct_edgeAct he.invStruct.homInvId a).trans ha

section Coordinate

variable {b : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ finPointedOp.{u}}
  {q : (Λ[2, 2] : SSet.{u}) ⟶ tuple C} (hq : q ≫ proj C = join.inr _ _ ≫ b)
  {E : Set (C _⦋1⦌)}

/-- The data of a coordinate of a cone over a cospan `q` of tuples and of a limit cone in this
coordinate, whose legs satisfy the conditions needed below. -/
private structure CoordinateLimit (E : Set (C _⦋1⦌)) (x : ℕ) where
  coord : Coordinate b x
  cone : join Δ[0] coord.shape ⟶ C
  inr_cone : join.inr _ _ ≫ cone = coord.diagram q hq
  isLimitCone : IsLimitCone cone
  exists_vertex (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) (a : ℕ)
    (ha : IsValid (b.app _ ((join.inr _ _).app _ k)) a)
    (hx : edgeAct (b.app _ (join.mixed conePoint k)) a = x) :
    ∃ l, coord.map.app _ l = k ∧ coord.num l = a
  leg_zero (l) (hl : coord.map.app _ l = horn.const 0 2 0 _) :
    cone.app _ (join.mixed conePoint l) ∈ E
  leg_zero' (l) (hl : coord.map.app _ l = horn.const 0 2 0 _)
    (h : ∀ a, edgeAct ((proj C).app _ (yonedaEquiv (horn₂₂.ι₀₂ ≫ q))) a ≠ coord.num l) :
    (Edge.mk' (cone.app _ (join.mixed conePoint l))).IsEquivalence
  isLimitCone_map {D : SSet.{u}} [Quasicategory D] {F : Set (D _⦋1⦌)} (f : C ⟶ D)
    (hf : IsGeometricSetupHom E F f) : IsLimitCone (cone ≫ f)
  leg_one (l) (hl : coord.map.app _ l = horn.const 0 2 1 _)
    (h : ∀ a ha, (Edge.mk' (component (yonedaEquiv (horn₂₂.ι₀₂ ≫ q)) a ha)).IsEquivalence) :
    (Edge.mk' (cone.app _ (join.mixed conePoint l))).IsEquivalence

include hq in
private lemma proj_app_eq (i : Δ[1] ⟶ (Λ[2, 2] : SSet.{u})) :
    (proj C).app _ (yonedaEquiv (i ≫ q)) = (join.inr _ _ ≫ b).app _ (yonedaEquiv i) := by
  rw [← hq, NatTrans.comp_app, ConcreteCategory.comp_apply, yonedaEquiv_comp]

/-- The legs of a cone over a cospan of finite pointed sets, along the edge from `0` to `2`. -/
private lemma edgeAct_zero_two (a : ℕ) :
    edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 0 _)))
      (edgeAct ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₀₂)) a) =
    edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 2 _))) a := by
  have h := edgeAct_mixed_edgeAct b conePoint (yonedaEquiv horn₂₂.ι₀₂) a
  rwa [horn₂₂.δ_one_yonedaEquiv_ι₀₂, horn₂₂.δ_zero_yonedaEquiv_ι₀₂] at h

/-- The legs of a cone over a cospan of finite pointed sets, along the edge from `1` to `2`. -/
private lemma edgeAct_one_two (a : ℕ) :
    edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 1 _)))
      (edgeAct ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₁₂)) a) =
    edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 2 _))) a := by
  have h := edgeAct_mixed_edgeAct b conePoint (yonedaEquiv horn₂₂.ι₁₂) a
  rwa [horn₂₂.δ_one_yonedaEquiv_ι₁₂, horn₂₂.δ_zero_yonedaEquiv_ι₁₂] at h

private lemma δ_zero_leg (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    finPointedOp.δ 0 (b.app _ (join.mixed conePoint k)) = b.app _ ((join.inr _ _).app _ k) := by
  rw [← δ_naturality_apply, join.δ_zero_mixed]

/-- An element at the cone point comes from the vertex `0`, if the leg at `0` is an
isomorphism. -/
private lemma exists_isValid_zero {x : ℕ} (hx : IsElement b x)
    (h₀ : (Edge.mk' (b.app _ (join.mixed conePoint (horn.const 0 2 0 _)))).IsEquivalence) :
    ∃ a, IsValid (b.app _ ((join.inr _ _).app _ (horn.const 0 2 0 _))) a ∧
      edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 0 _))) a = x := by
  have h : IsValid (finPointedOp.δ 1 (b.app _ (join.mixed conePoint (horn.const 0 2 0 _)))) x := by
    rw [← δ_naturality_apply, join.δ_one_mixed, IsValid, ← σ_naturality_apply,
      ← σ_naturality_apply]
    refine Eq.trans (congrArg (edgeAct · x) ?_) hx.1
    refine congrArg (b.app _) (congrArg ((join.inl _ _).app _) ?_)
    exact stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨a, ha, hax⟩ := exists_isValid_edgeAct_eq h₀ h
  exact ⟨a, by rwa [δ_zero_leg] at ha, hax⟩

/-- An element at the vertex `1` comes from the vertex `2`, if the edge from `1` to `2` is an
isomorphism. -/
private lemma exists_isValid_two
    (hf : (Edge.mk' ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₁₂))).IsEquivalence) {a : ℕ}
    (ha : IsValid (b.app _ ((join.inr _ _).app _ (horn.const 0 2 1 _))) a) :
    ∃ w, IsValid (b.app _ ((join.inr _ _).app _ (horn.const 0 2 2 _))) w ∧
      edgeAct ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₁₂)) w = a := by
  obtain ⟨w, hw, hwa⟩ := exists_isValid_edgeAct_eq hf (a := a) (by
    rwa [← δ_naturality_apply, horn₂₂.δ_one_yonedaEquiv_ι₁₂])
  exact ⟨w, by rwa [← δ_naturality_apply, horn₂₂.δ_zero_yonedaEquiv_ι₁₂] at hw, hwa⟩

private lemma full_const_zero ⦃n : SimplexCategoryᵒᵖ⦄ (s : (Λ[2, 2] : SSet.{u}).obj n)
    (h : ∀ j, (Λ[2, 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop j).op s ∈
      (Subcomplex.range (const (horn.const 0 2 0 _) : Δ[0] ⟶ (Λ[2, 2] : SSet.{u}))).obj _) :
    s ∈ (Subcomplex.range (const (horn.const 0 2 0 _) : Δ[0] ⟶ (Λ[2, 2] : SSet.{u}))).obj n := by
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  refine ⟨stdSimplex.const 0 0 _, Subtype.ext (stdSimplex.ext _ _ fun j ↦ ?_)⟩
  obtain ⟨t, ht⟩ := h j
  exact congrArg (fun v ↦ v.val 0) ht

variable [Quasicategory C]

/-- The coordinate at an element which does not come from the vertex `2` of the cospan. -/
private lemma nonempty_coordinateLimit_of_forall_ne (hE : IsGeometricSetup C E) {x : ℕ}
    (hx : IsElement b x)
    (h₀ : (Edge.mk' (b.app _ (join.mixed conePoint (horn.const 0 2 0 _)))).IsEquivalence)
    (hf : (Edge.mk' ((proj C).app _ (yonedaEquiv (horn₂₂.ι₁₂ ≫ q)))).IsEquivalence)
    (h : ∀ a, edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 2 _))) a ≠ x) :
    Nonempty (CoordinateLimit hq E x) := by
  rw [proj_app_eq hq] at hf
  obtain ⟨a₀, ha₀, hax⟩ := exists_isValid_zero hx h₀
  let i : Δ[0] ⟶ (Λ[2, 2] : SSet.{u}) := const (horn.const 0 2 0 _)
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
  have hp (p : (Δ[0] : SSet.{u}) _⦋0⦌) : p = conePoint :=
    stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
  have huniq (p k a) (ha : IsValid (b.app _ ((join.inr _ _).app _ k)) a)
      (hak : edgeAct (b.app _ (join.mixed p k)) a = x) : ∃ l, i.app _ l = k ∧ a₀ = a := by
      obtain rfl := hp p
      obtain rfl | rfl | rfl := horn₂₂.vertex_cases k
      · rw [horn₂₂.δ_one_yonedaEquiv_ι₀₂] at ha hak
        refine ⟨conePoint, horn₂₂.δ_one_yonedaEquiv_ι₀₂.symm, ?_⟩
        exact eq_of_edgeAct_eq h₀ (by rwa [δ_zero_leg]) (by rwa [δ_zero_leg]) (hax.trans hak.symm)
      · rw [horn₂₂.δ_one_yonedaEquiv_ι₁₂] at ha hak
        obtain ⟨w, -, rfl⟩ := exists_isValid_two hf ha
        rw [edgeAct_one_two] at hak
        exact (h w hak).elim
      · rw [horn₂₂.δ_zero_yonedaEquiv_ι₀₂] at hak
        exact (h a hak).elim
  let S : Coordinate b x := Coordinate.ofMono i full_const_zero (fun _ ↦ a₀) hx
    (fun p l ↦ by obtain rfl := hp p; exact hax) huniq
  obtain ⟨z, hz⟩ := exists_eq_const (S.diagram q hq)
  obtain ⟨c, hc⟩ := slice.exists_isLimit_const z
  have hc' := (slice.isLimit_iff_isLimitCone c).1 hc
  have heq (l) : (Edge.mk' ((slice.objEquiv c).val.app _ (join.mixed conePoint l))).IsEquivalence :=
    (isLimitCone_iff_of_point _ l).1 hc'
  exact ⟨{
    coord := S
    cone := (slice.objEquiv c).val
    inr_cone := (slice.objEquiv c).property.trans hz.symm
    isLimitCone := hc'
    exists_vertex := huniq conePoint
    leg_zero := fun l _ ↦ hE.mem_of_isEquivalence _ (heq l)
    leg_zero' := fun l _ _ ↦ heq l
    isLimitCone_map := fun f _ ↦ (isLimitCone_iff_of_point _ conePoint).2
      ((Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' _).map f) (e' := Edge.mk' _) rfl).1
        ((heq conePoint).map f))
    leg_one := fun l hl _ ↦ (horn₂₂.const_ne hl).elim }⟩

/-- The coordinate at an element which comes from the vertex `2` of the cospan. -/
private lemma nonempty_coordinateLimit_of_eq (hE : IsGeometricSetup C E) {x w : ℕ}
    (hx : IsElement b x)
    (h₀ : (Edge.mk' (b.app _ (join.mixed conePoint (horn.const 0 2 0 _)))).IsEquivalence)
    (hf : yonedaEquiv (horn₂₂.ι₁₂ ≫ q) ∈ edges E)
    (hwx : edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 2 _))) w = x)
    (huniq : ∀ w', IsValid (b.app _ ((join.inr _ _).app _ (horn.const 0 2 2 _))) w' →
      edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 2 _))) w' = x → w' = w) :
    Nonempty (CoordinateLimit hq E x) := by
  have hf₁ := hf.1
  rw [proj_app_eq hq] at hf₁
  let a₀ := edgeAct ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₀₂)) w
  let y₀ := edgeAct ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₁₂)) w
  have ha₀ : IsValid (b.app _ ((join.inr _ _).app _ (horn.const 0 2 0 _))) a₀ := by
    have := isValid_edgeAct ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₀₂)) w
    rwa [← δ_naturality_apply, horn₂₂.δ_one_yonedaEquiv_ι₀₂] at this
  have hax : edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 0 _))) a₀ = x :=
    (edgeAct_zero_two w).trans hwx
  have hyx : edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 1 _))) y₀ = x :=
    (edgeAct_one_two w).trans hwx
  classical
  let num (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : ℕ :=
    if k = horn.const 0 2 0 _ then a₀ else if k = horn.const 0 2 1 _ then y₀ else w
  have num₀ : num (horn.const 0 2 0 _) = a₀ := by simp [num]
  have num₁ : num (horn.const 0 2 1 _) = y₀ := by simp [num, horn₂₂.const_ne.symm]
  have num₂ : num (horn.const 0 2 2 _) = w := by
    have h (i : Fin 3) (hi : i ≠ 2) :
        (horn.const 0 2 2 _ : (Λ[2, 2] : SSet.{u}) _⦋0⦌) ≠ horn.const 0 2 i _ :=
      fun h ↦ hi (congrArg (fun v ↦ v.val 0) h).symm
    simp [num, h 0 (by decide), h 1 (by decide)]
  have hp (p : (Δ[0] : SSet.{u}) _⦋0⦌) : p = conePoint :=
    stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
  have huniq' (p k a) (ha : IsValid (b.app _ ((join.inr _ _).app _ k)) a)
      (hak : edgeAct (b.app _ (join.mixed p k)) a = x) : num k = a := by
    obtain rfl := hp p
    obtain rfl | rfl | rfl := horn₂₂.vertex_cases k
    · rw [horn₂₂.δ_one_yonedaEquiv_ι₀₂] at ha hak ⊢
      rw [num₀]
      exact eq_of_edgeAct_eq h₀ (by rwa [δ_zero_leg]) (by rwa [δ_zero_leg]) (hax.trans hak.symm)
    · rw [horn₂₂.δ_one_yonedaEquiv_ι₁₂] at ha hak ⊢
      obtain ⟨w', hw', rfl⟩ := exists_isValid_two hf₁ ha
      rw [edgeAct_one_two] at hak
      rw [num₁, huniq w' hw' hak]
    · rw [horn₂₂.δ_zero_yonedaEquiv_ι₀₂] at ha hak ⊢
      rw [num₂, huniq a ha hak]
  let S : Coordinate b x := Coordinate.ofMono (𝟙 _) (fun _ s _ ↦ ⟨s, rfl⟩) num hx
    (fun p l ↦ by
      obtain rfl := hp p
      obtain rfl | rfl | rfl := horn₂₂.vertex_cases l
      · rw [horn₂₂.δ_one_yonedaEquiv_ι₀₂, num₀]
        exact hax
      · rw [horn₂₂.δ_one_yonedaEquiv_ι₁₂, num₁]
        exact hyx
      · rw [horn₂₂.δ_zero_yonedaEquiv_ι₀₂, num₂]
        exact hwx)
    (fun p k a ha hak ↦ ⟨k, rfl, huniq' p k a ha hak⟩)
  let d : (Λ[2, 2] : SSet.{u}) ⟶ C := S.diagram q hq
  have hd (i : Δ[1] ⟶ (Λ[2, 2] : SSet.{u}))
      (hi : (Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv i) = horn.const 0 2 2 _)
      (h : edgeAct ((proj C).app _ (yonedaEquiv (i ≫ q))) w ≠ 0) :
      yonedaEquiv (i ≫ d) = component (yonedaEquiv (i ≫ q)) w h := by
    have e : q.app _ (yonedaEquiv i) = yonedaEquiv (i ≫ q) := (yonedaEquiv_comp _ _).symm
    have e' : num ((Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv i)) = w := by rw [hi, num₂]
    have h' : edgeAct ((proj C).app _ (q.app _ (yonedaEquiv i)))
        (num ((Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv i))) ≠ 0 := by rwa [e, e']
    rw [yonedaEquiv_comp]
    exact (S.diagram_app_edge q hq (yonedaEquiv i) h').trans (component_congr e e' h')
  have ne (e) (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌)
      (h : edgeAct (b.app _ (join.mixed conePoint k)) (edgeAct e w) = x) : edgeAct e w ≠ 0 :=
    fun h' ↦ hx.2 (by rw [← h, h', edgeAct_zero])
  have hf₂ : edgeAct ((proj C).app _ (yonedaEquiv (horn₂₂.ι₁₂ ≫ q))) w ≠ 0 := by
    rw [proj_app_eq hq]
    exact ne _ _ hyx
  have hg₂ : edgeAct ((proj C).app _ (yonedaEquiv (horn₂₂.ι₀₂ ≫ q))) w ≠ 0 := by
    rw [proj_app_eq hq]
    exact ne _ _ hax
  have hdf := hd _ horn₂₂.δ_zero_yonedaEquiv_ι₁₂ hf₂
  have hdg := hd _ horn₂₂.δ_zero_yonedaEquiv_ι₀₂ hg₂
  obtain ⟨σ, hσd, hσ⟩ := hE.exists_isPullbackSquare d (hdf ▸ hf.2 w hf₂)
  have hσ₁ : (square.edgeFst σ 1).edge ∈ E := by
    rw [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hσd, hdf]
    exact hf.2 w hf₂
  have hσ₂ : (square.edgeSnd σ 1).edge = component _ w hg₂ := by
    rw [square.edgeSnd_edge, ← square.ι_one_comp_cospan, hσd, hdg]
  exact ⟨{
    coord := S
    cone := square.coneIso.hom ≫ σ
    inr_cone := (square.cospan_def σ).symm.trans hσd
    isLimitCone := (isLimitCone_coneIso_hom_comp_iff σ).2 hσ
    exists_vertex := fun k a ha hak ↦ ⟨k, rfl, huniq' conePoint k a ha hak⟩
    leg_zero := fun l hl ↦ by
      obtain rfl : l = horn.const 0 2 0 _ := hl
      have := hE.mem_of_isPullbackSquare hσ hσ₁
      rwa [square.edgeFst_zero_eq_app_mixed] at this
    leg_zero' := fun l hl h ↦ by
      obtain rfl : l = horn.const 0 2 0 _ := hl
      refine (h w ?_).elim
      rw [proj_app_eq hq]
      exact num₀.symm
    isLimitCone_map := fun f hf ↦ by
      exact (isLimitCone_coneIso_hom_comp_iff (σ ≫ f)).2 (hf.isPullbackSquare hσ hσ₁)
    leg_one := fun l hl h ↦ by
      obtain rfl : l = horn.const 0 2 1 _ := hl
      have := isGeometricSetup_core.edgeSnd_mem_of_isPullbackSquare hσ
        ((Edge.edge_mem_core_iff (Edge.mk' _)).2 (by have := h w hg₂; rwa [← hσ₂] at this))
      rw [square.edgeSnd_zero_eq_app_mixed] at this
      exact (Edge.edge_mem_core_iff (Edge.mk' _)).1 this }⟩

/-- The number read at the cone point from an element at a vertex is an element. -/
private lemma isElement_edgeAct (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) (a : ℕ)
    (h : edgeAct (b.app _ (join.mixed conePoint k)) a ≠ 0) :
    IsElement b (edgeAct (b.app _ (join.mixed conePoint k)) a) := by
  refine ⟨?_, h⟩
  have H := isValid_edgeAct (b.app _ (join.mixed conePoint k)) a
  rw [← δ_naturality_apply, join.δ_one_mixed, IsValid, ← σ_naturality_apply,
    ← σ_naturality_apply] at H
  refine Eq.trans (congrArg (edgeAct · _) ?_) H
  refine congrArg (b.app _) (congrArg ((join.inl _ _).app _) ?_)
  exact stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _

/-- **Pullbacks of tuples along a map which changes one component.** Let `f : Y ⟶ Z` be a map of
tuples over an isomorphism with components in `E`, and `g : X ⟶ Z` a map such that every
component of `X` maps to at most one component of `Z`. Then the pullback of `f` along `g` exists,
its projection to `X` lies over an isomorphism with components in `E`, and it is an equivalence
in the components which do not map to a component of `Z`. If the components of `g` are
equivalences, so are those of the projection to `Y`. This pullback is preserved by the maps of
tuples induced by the morphisms of geometric setups. -/
theorem exists_isPullbackSquare_of_injective (hE : IsGeometricSetup C E)
    (q : (Λ[2, 2] : SSet.{u}) ⟶ tuple C) (hf : yonedaEquiv (horn₂₂.ι₁₂ ≫ q) ∈ edges E)
    (hg : ∀ w w', IsValid ((proj C).app _ (q.app _ (horn.const 0 2 2 _))) w →
      IsValid ((proj C).app _ (q.app _ (horn.const 0 2 2 _))) w' →
      edgeAct ((proj C).app _ (yonedaEquiv (horn₂₂.ι₀₂ ≫ q))) w =
        edgeAct ((proj C).app _ (yonedaEquiv (horn₂₂.ι₀₂ ≫ q))) w' →
      edgeAct ((proj C).app _ (yonedaEquiv (horn₂₂.ι₀₂ ≫ q))) w ≠ 0 → w = w') :
    ∃ s : Δ[1] ⊗ Δ[1] ⟶ tuple C, square.cospan s = q ∧ IsPullbackSquare s ∧
      (square.edgeFst s 0).edge ∈ edges E ∧
      (∀ a h, (∀ w, edgeAct ((proj C).app _ (yonedaEquiv (horn₂₂.ι₀₂ ≫ q))) w ≠
          edgeAct (finPointedOp.σ 0 ((proj C).app _ (q.app _ (horn.const 0 2 0 _)))) a) →
        (Edge.mk' (component (square.edgeFst s 0).edge a h)).IsEquivalence) ∧
      ((∀ a h, (Edge.mk' (component (yonedaEquiv (horn₂₂.ι₀₂ ≫ q)) a h)).IsEquivalence) →
        ∀ a h, (Edge.mk' (component (square.edgeSnd s 0).edge a h)).IsEquivalence) ∧
      ∀ {D : SSet.{u}} [Quasicategory D] {F : Set (D _⦋1⦌)} (f : C ⟶ D),
        IsGeometricSetupHom E F f → IsPullbackSquare (s ≫ map f) := by
  have hf₁ : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ q ≫ proj C))).IsEquivalence := by
    rw [← Category.assoc, yonedaEquiv_comp]
    exact hf.1
  obtain ⟨c₀, hc₀⟩ := slice.exists_isLimit_horn₂₂_of_isEquivalence (q ≫ proj C) hf₁
  obtain ⟨b, hq, hb⟩ : ∃ b : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ finPointedOp.{u},
      q ≫ proj C = join.inr _ _ ≫ b ∧ IsLimitCone b :=
    ⟨_, (slice.objEquiv c₀).property.symm, (slice.isLimit_iff_isLimitCone c₀).1 hc₀⟩
  have h₀ := (isLimitCone_iff_of_isEquivalence b (by rwa [← hq])).1 hb
  have hv (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : (proj C).app _ (q.app _ k) =
      b.app _ ((join.inr _ _).app _ k) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋0⦌)) k
  rw [hv, proj_app_eq hq] at hg
  have hD (x) (hx : IsElement b x) : Nonempty (CoordinateLimit hq E x) := by
    by_cases h : ∃ a, edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 2 _))) a = x
    · obtain ⟨a, ha⟩ := h
      let e := Edge.mk' (b.app _ (join.mixed conePoint (horn.const 0 2 2 _)))
      have hw := edgeAct_edgeAct_id e a
      have hw' := isValid_iff.2 (edgeAct_id_edgeAct (Edge.id (finPointedOp.δ 0 e.edge)) a)
      rw [Edge.mk'_edge, δ_zero_leg] at hw' hw
      refine nonempty_coordinateLimit_of_eq hq hE hx h₀ hf (hw.trans ha) fun w' h' hx' ↦ ?_
      have hne (w) (h : edgeAct (b.app _ (join.mixed conePoint (horn.const 0 2 2 _))) w = x) :
          edgeAct ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₀₂)) w ≠ 0 := fun h' ↦ hx.2 (by
        rw [← h, ← edgeAct_zero_two, h', edgeAct_zero])
      have hval (w) : IsValid (finPointedOp.δ 0
          (b.app _ (join.mixed conePoint (horn.const 0 2 0 _))))
          (edgeAct ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₀₂)) w) := by
        have := isValid_edgeAct ((join.inr _ _ ≫ b).app _ (yonedaEquiv horn₂₂.ι₀₂)) w
        rw [← δ_naturality_apply, horn₂₂.δ_one_yonedaEquiv_ι₀₂] at this
        rwa [δ_zero_leg]
      refine hg _ _ h' hw' (eq_of_edgeAct_eq h₀ (hval _) (hval _) ?_) (hne _ hx')
      rw [edgeAct_zero_two, edgeAct_zero_two, hx']
      exact (hw.trans ha).symm
    · exact nonempty_coordinateLimit_of_forall_ne hq hE hx h₀ hf.1 (not_exists.1 h)
  let D x hx := (hD x hx).some
  obtain ⟨c, hc, hcq, hcl, hcone⟩ := exists_isLimitCone q hq hb (fun x hx ↦ (D x hx).coord)
    (fun x hx ↦ (D x hx).cone) (fun x hx ↦ (D x hx).inr_cone) (fun x hx ↦ (D x hx).isLimitCone)
  -- The components of the legs of `c` are the legs of the chosen limit cones.
  have key (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) (a : ℕ)
      (h : edgeAct ((proj C).app _ (c.app _ (join.mixed conePoint k))) a ≠ 0) :
      ∃ (x : ℕ) (hx : IsElement b x) (l : (D x hx).coord.shape _⦋0⦌),
        (D x hx).coord.map.app _ l = k ∧ (D x hx).coord.num l =
          edgeAct (finPointedOp.σ 0 (b.app _ ((join.inr _ _).app _ k))) a ∧
        component _ a h = (D x hx).cone.app _ (join.mixed conePoint l) := by
    have hcb : (proj C).app _ (c.app _ (join.mixed conePoint k)) =
        b.app _ (join.mixed conePoint k) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋1⦌)) _
    have h' := h
    rw [hcb] at h'
    have hx := isElement_edgeAct k a h'
    let e := Edge.mk' (b.app _ (join.mixed conePoint k))
    have hw := edgeAct_edgeAct_id e a
    have hw' := isValid_iff.2 (edgeAct_id_edgeAct (Edge.id (finPointedOp.δ 0 e.edge)) a)
    rw [Edge.mk'_edge, δ_zero_leg, Edge.id_edge] at hw'
    rw [Edge.id_edge, Edge.mk'_edge, δ_zero_leg] at hw
    obtain ⟨l, hl, hl'⟩ := (D _ hx).exists_vertex k _ hw' hw
    refine ⟨_, hx, l, hl, hl', ?_⟩
    have hn : edgeAct ((proj C).app _ (c.app _ (join.mixed conePoint
        ((D _ hx).coord.map.app _ l)))) ((D _ hx).coord.num l) ≠ 0 := by
      rw [hl, hl', hcb, hw]
      exact h'
    rw [← hcone _ hx, Coordinate.cone_app_mixed _ c hc conePoint l hn]
    let f := Edge.mk' (c.app _ (join.mixed conePoint k))
    have e₁ : edgeAct (finPointedOp.σ 0 (b.app _ ((join.inr _ _).app _ k))) a =
        edgeAct ((proj C).app _ (Edge.id ((tuple C).δ 0 f.edge)).edge) a := by
      rw [Edge.id_edge, σ_naturality_apply, δ_naturality_apply, Edge.mk'_edge, hcb, δ_zero_leg]
    refine ((component_congr (congrArg (fun k ↦ c.app _ (join.mixed conePoint k)) hl)
      (hl'.trans e₁) hn).trans (component_edgeAct_id f a _ h)).symm
  refine ⟨square.coneIso.inv ≫ c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [square.cospan_def, Iso.hom_inv_id_assoc, hcq]
  · rw [← isLimitCone_coneIso_hom_comp_iff, Iso.hom_inv_id_assoc]
    exact hcl
  · rw [square.edgeFst_zero_eq_app_mixed, Iso.hom_inv_id_assoc]
    refine ⟨?_, fun a h ↦ ?_⟩
    · have hcb : (proj C).app _ (c.app _ (join.mixed conePoint (horn.const 0 2 0 _))) =
          b.app _ (join.mixed conePoint (horn.const 0 2 0 _)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋1⦌)) _
      rwa [hcb]
    · obtain ⟨x, hx, l, hl, -, h'⟩ := key _ a h
      rw [h']
      exact (D x hx).leg_zero l hl
  · rw [square.edgeFst_zero_eq_app_mixed, Iso.hom_inv_id_assoc]
    intro a h hw
    rw [hv] at hw
    obtain ⟨x, hx, l, hl, hl', h'⟩ := key _ a h
    rw [h']
    exact (D x hx).leg_zero' l hl fun w ↦ hl' ▸ hw w
  · rw [square.edgeSnd_zero_eq_app_mixed, Iso.hom_inv_id_assoc]
    intro hg' a h
    obtain ⟨x, hx, l, hl, -, h'⟩ := key _ a h
    rw [h']
    exact (D x hx).leg_one l hl hg'
  · intro B _ F f hf
    rw [← isLimitCone_coneIso_hom_comp_iff, ← Category.assoc, Iso.hom_inv_id_assoc]
    refine isLimitCone_of_coordinate hb (fun x hx ↦ (D x hx).coord) (c ≫ map f)
      (by rw [Category.assoc, map_proj, hc]) fun x hx ↦ ?_
    rw [cone_comp_map (D x hx).coord f c hc, hcone x hx]
    exact (D x hx).isLimitCone_map f hf

end Coordinate

end tuple

end SSet
