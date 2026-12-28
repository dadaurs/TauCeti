/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Corner
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PullbackEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout

/-!
# Pullbacks along a base change

Let `C` be a quasicategory and `σ` a pullback square in `C`

```
  p ⟶ y
  |   |
  v   v
  w ⟶ z
```

If the composite `x ⟶ w ⟶ z` admits a pullback along `y ⟶ z`, then `x ⟶ w` admits a pullback
along `p ⟶ w`, and the two pullbacks have the same projection to `x`
(`SSet.IsPullbackSquare.exists_isPullbackSquare_left`). This is the existence part of the pasting
law for pullbacks: the left square of a rectangle is constructed from the right square and the
outer one.

The proof compares cones over three diagrams. Let `M` be the shape obtained by gluing the triangle
`x ⟶ w ⟶ z` to the square `σ` along `w ⟶ z`. Restriction of cones from `M` to the cospan
`x ⟶ w ⟵ p` is a trivial fibration because this cospan is left anodyne in `M`. Restriction from
`M` to the cospan `x ⟶ z ⟵ y` is one because `σ` is a pullback square and `x ⟶ z` is left anodyne
in the triangle.

An edge `f` *admits base changes in a class `F`* of edges (`SSet.AdmitsBaseChange`) if every edge
with the same target has a pullback along `f`, whose projection lies in `F`. By the pasting law this
property is stable under composition (`SSet.AdmitsBaseChange.comp`), and by the above it is stable
under base change (`SSet.AdmitsBaseChange.of_isPullbackSquare`).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MorphismProperty Simplicial

namespace SSet

open modelCategoryQuillen

namespace pasting

/-- The edge `(1, 0) ⟶ (1, 1)` of the square. -/
private noncomputable abbrev bot : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1])

/-- The edge `(0, b) ⟶ (1, b)` of the square. -/
private noncomputable abbrev side (b : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 b _))

private lemma δ_zero_side : stdSimplex.{u}.δ (0 : Fin 2) ≫ side 0 = stdSimplex.δ 1 ≫ bot := by
  rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, comp_const,
    comp_const, Category.comp_id, Category.comp_id]
  congr 1 <;> exact yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)

private lemma δ_zero_side_one : stdSimplex.{u}.δ (0 : Fin 2) ≫ side 1 = stdSimplex.δ 0 ≫ bot := by
  rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, comp_const,
    Category.comp_id]
  congr 1 <;> exact yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)

private lemma δ_zero_δ_one : stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
    stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)

private lemma δ_zero_δ_two : stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ 1 ≫ stdSimplex.δ 0 :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)

private lemma δ_one_δ_two : stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ 1 ≫ stdSimplex.δ 1 :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)

private lemma leftAnodyneExtensions_side : leftAnodyneExtensions (side.{u} 0) := by
  refine leftAnodyneExtensions.lift_const ?_ _
  have h : leftAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
    rw [← horn.ι_ι 0 1 (by decide)]
    have := horn.isIso_ι_one 0 1 (by decide)
    exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isIso _)
      (leftAnodyneExtensions.horn_ι (by decide))
  convert h using 1
  exact yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)

variable {M : SSet.{u}} {a : Δ[2] ⟶ M} {b : Δ[1] ⊗ Δ[1] ⟶ M}

/-- The cospan `x ⟶ w ⟵ p` is left anodyne in the glued shape. -/
private lemma leftAnodyneExtensions_left (sq : IsPushout (stdSimplex.δ 0) bot a b)
    (j : (Λ[2, 2] : SSet.{u}) ⟶ M) (h₀ : horn₂₂.ι₀₂ ≫ j = stdSimplex.δ 2 ≫ a)
    (h₁ : horn₂₂.ι₁₂ ≫ j = side 0 ≫ b) : leftAnodyneExtensions j := by
  let k := pushout.inl (horn₂₂.ι₁₂.{u}) (side 0)
  let l := pushout.inr (horn₂₂.ι₁₂.{u}) (side 0)
  have sqB : IsPushout horn₂₂.ι₁₂ (side 0) k l := IsPushout.of_hasPushout _ _
  let v := sqB.desc j b h₁
  have hk : k ≫ v = j := sqB.inl_desc _ _ _
  have hl : l ≫ v = b := sqB.inr_desc _ _ _
  have P₁ : IsPushout (stdSimplex.δ 1 ≫ bot) (stdSimplex.δ 0) l (horn₂₂.ι₀₂ ≫ k) := by
    rw [← δ_zero_side]
    exact horn₂₂.isPushout.flip.paste_horiz sqB.flip |>.flip.flip
  let h := horn₂₁.isPushout.desc (horn₂₂.ι₀₂ ≫ k) (bot ≫ l) (by rw [← P₁.w, Category.assoc])
  have hh₀ : horn₂₁.ι₀₁ ≫ h = horn₂₂.ι₀₂ ≫ k := horn₂₁.isPushout.inl_desc _ _ _
  have hh₁ : horn₂₁.ι₁₂ ≫ h = bot ≫ l := horn₂₁.isPushout.inr_desc _ _ _
  have P₂ : IsPushout bot horn₂₁.ι₁₂ l h :=
    IsPushout.of_left (by rwa [hh₀]) hh₁.symm horn₂₁.isPushout.flip
  have P₃ : IsPushout h Λ[2, 1].ι v a := by
    refine IsPushout.of_top (h₁₁ := bot) (v₁₁ := horn₂₁.ι₁₂) (v₁₂ := l) ?_ ?_ P₂
    · rw [hl, horn.ι_ι]
      exact sq.flip
    · refine horn₂₁.isPushout.hom_ext ?_ ?_
      · rw [reassoc_of% hh₀, hk, h₀, horn.ι_ι_assoc]
      · rw [reassoc_of% hh₁, hl, horn.ι_ι_assoc, sq.w]
  rw [← hk]
  exact leftAnodyneExtensions.comp_mem _ _
    (leftAnodyneExtensions.of_isPushout sqB leftAnodyneExtensions_side)
    (leftAnodyneExtensions.of_isPushout P₃ (leftAnodyneExtensions.horn_ι (by decide)))

variable {C : SSet.{u}} [Quasicategory C]

/-- If the square of the glued shape is sent to a pullback square, restriction of cones to the
cospan `x ⟶ z ⟵ y` is a trivial fibration. -/
private lemma rlp_right (sq : IsPushout (stdSimplex.δ 0) bot a b)
    (j : (Λ[2, 2] : SSet.{u}) ⟶ M) (h₀ : horn₂₂.ι₀₂ ≫ j = stdSimplex.δ 1 ≫ a)
    (h₁ : horn₂₂.ι₁₂ ≫ j = side 1 ≫ b) (m : M ⟶ C) (hm : IsPullbackSquare (b ≫ m)) :
    Mono j ∧ (monomorphisms SSet.{u}).rlp (slice.map j (𝟙 C) (by simp) :
      slice m ⟶ slice (j ≫ m)) := by
  let r := pushout.inl (horn₂₂.ι₀₂.{u}) (stdSimplex.δ 0)
  let l := pushout.inr (horn₂₂.ι₀₂.{u}) (stdSimplex.δ 0)
  have sqA : IsPushout horn₂₂.ι₀₂ (stdSimplex.δ 0) r l := IsPushout.of_hasPushout _ _
  have hc₀ : horn₂₂.ι₀₂ ≫ square.cospan (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) = bot := by
    rw [square.ι_one_comp_cospan, Category.comp_id]
  have hc₁ : horn₂₂.ι₁₂ ≫ square.cospan (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) = side 1 := by
    rw [square.ι_zero_comp_cospan, Category.comp_id]
  let v := sqA.desc (square.cospan (𝟙 _) ≫ b) a (by rw [reassoc_of% hc₀, sq.w])
  have hr : r ≫ v = square.cospan (𝟙 _) ≫ b := sqA.inl_desc _ _ _
  have hl : l ≫ v = a := sqA.inr_desc _ _ _
  have P₁ : IsPushout (square.cospan (𝟙 _)) r b v :=
    IsPushout.of_left (by rw [hc₀, hl]; exact sq.flip) hr.symm sqA
  have P₂ : IsPushout (stdSimplex.δ 0 ≫ stdSimplex.δ 1) (stdSimplex.δ 0) l
      (horn₂₂.ι₁₂ ≫ r) := by
    rw [δ_zero_δ_one]
    exact horn₂₂.isPushout.paste_horiz sqA.flip
  let i := horn₂₂.isPushout.desc (stdSimplex.δ 1 ≫ l) (horn₂₂.ι₁₂ ≫ r)
    (by rw [← P₂.w, Category.assoc])
  have hi₀ : horn₂₂.ι₀₂ ≫ i = stdSimplex.δ 1 ≫ l := horn₂₂.isPushout.inl_desc _ _ _
  have hi₁ : horn₂₂.ι₁₂ ≫ i = horn₂₂.ι₁₂ ≫ r := horn₂₂.isPushout.inr_desc _ _ _
  have P₃ : IsPushout (stdSimplex.δ 1) horn₂₂.ι₀₂ l i :=
    IsPushout.of_left (by rwa [hi₁]) hi₀.symm horn₂₂.isPushout
  have hj : i ≫ v = j := by
    refine horn₂₂.isPushout.hom_ext ?_ ?_
    · rw [reassoc_of% hi₀, hl, h₀]
    · rw [reassoc_of% hi₁, hr, reassoc_of% hc₁, h₁]
  have hi : leftAnodyneExtensions i :=
    leftAnodyneExtensions.of_isPushout P₃.flip leftAnodyneExtensions.δ_two_one
  have hv : (monomorphisms SSet.{u}).rlp (slice.map v (𝟙 C) (by simp) :
      slice m ⟶ slice (v ≫ m)) :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (slice.isPullback_map_of_isPushout P₁ (p := m) (pB := b ≫ m) (pD := v ≫ m)
        (pA := square.cospan (b ≫ m)) (by simp) (by simp)
        (by simp [square.cospan_def]) (by rw [Category.comp_id, reassoc_of% hr]
                                          simp [square.cospan_def]))
      ((square.isPullbackSquare_iff_rlp_cospan _).1 hm)
  have hmi : Mono i := anodyneExtensions_le_monomorphisms _
    (leftAnodyneExtensions_le_anodyneExtensions _ hi)
  have hmv : Mono v := (monomorphisms SSet.{u}).of_isPushout P₁.flip
    (monomorphisms.infer_property (square.cospan (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u}))))
  subst hj
  refine ⟨inferInstance, ?_⟩
  have H := MorphismProperty.comp_mem _ _ _ hv (slice.rlp_map_of_leftAnodyneExtensions (v ≫ m) hi)
  rw [slice.map_comp] at H
  simpa using H

end pasting

variable {C : SSet.{u}} [Quasicategory C]

open pasting

omit [Quasicategory C] in
private lemma edgeFst_zero_eq (s : Δ[1] ⊗ Δ[1] ⟶ C) :
    (square.edgeFst s 0).edge = yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
      join.map (𝟙 _) (stdSimplex.δ 1 ≫ horn₂₂.ι₀₂) ≫ square.coneIso.hom ≫ s) := by
  rw [square.edgeFst_edge, ← square.stdSimplexIso_inv_comp_map_comp_coneIso_hom]
  simp only [Category.assoc]

/-- **Pullbacks along a base change**. Let `σ` be a pullback square with edge `π` from `(1, 0)` to
`(1, 1)`, and let `τ` be a pullback square with the same edge into `(1, 1)` from `(0, 1)`, whose
edge `g'` from `(1, 0)` is a composite of `g` with `π`. Then `g` and the base change
`(0, 0) ⟶ (1, 0)` of `σ` have a pullback, with the same projection to the source of `g` as `τ`. -/
theorem IsPullbackSquare.exists_isPullbackSquare_left {σ τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) (hτ : IsPullbackSquare τ) {x w z : C _⦋0⦌} {g : C.Edge x w}
    {π : C.Edge w z} {g' : C.Edge x z} (t : Edge.CompStruct g π g')
    (h₁ : (square.edgeSnd σ 1).edge = π.edge) (h₂ : (square.edgeSnd τ 1).edge = g'.edge)
    (h₃ : (square.edgeFst τ 1).edge = (square.edgeFst σ 1).edge) :
    ∃ s : Δ[1] ⊗ Δ[1] ⟶ C, (square.edgeSnd s 1).edge = g.edge ∧
      (square.edgeFst s 1).edge = (square.edgeFst σ 0).edge ∧
      (square.edgeFst s 0).edge = (square.edgeFst τ 0).edge ∧ IsPullbackSquare s := by
  obtain ⟨M, a, b, sq⟩ : ∃ (M : SSet.{u}) (a : Δ[2] ⟶ M) (b : Δ[1] ⊗ Δ[1] ⟶ M),
      IsPushout (stdSimplex.δ 0) bot a b := ⟨_, _, _, IsPushout.of_hasPushout _ _⟩
  -- The two cospans in the glued shape.
  obtain ⟨i, hi₀, hi₁⟩ : ∃ i : (Λ[2, 2] : SSet.{u}) ⟶ M,
      horn₂₂.ι₀₂ ≫ i = stdSimplex.δ 2 ≫ a ∧ horn₂₂.ι₁₂ ≫ i = side 0 ≫ b :=
    ⟨horn₂₂.isPushout.desc (stdSimplex.δ 2 ≫ a) (side 0 ≫ b) (by
      rw [reassoc_of% δ_zero_side, ← sq.w, reassoc_of% δ_zero_δ_two]),
      horn₂₂.isPushout.inl_desc _ _ _, horn₂₂.isPushout.inr_desc _ _ _⟩
  obtain ⟨j, hj₀, hj₁⟩ : ∃ j : (Λ[2, 2] : SSet.{u}) ⟶ M,
      horn₂₂.ι₀₂ ≫ j = stdSimplex.δ 1 ≫ a ∧ horn₂₂.ι₁₂ ≫ j = side 1 ≫ b :=
    ⟨horn₂₂.isPushout.desc (stdSimplex.δ 1 ≫ a) (side 1 ≫ b) (by
      rw [reassoc_of% δ_zero_side_one, ← sq.w, reassoc_of% δ_zero_δ_one]),
      horn₂₂.isPushout.inl_desc _ _ _, horn₂₂.isPushout.inr_desc _ _ _⟩
  -- The diagram of this shape given by the triangle `t` and the square `σ`.
  let m : M ⟶ C := sq.desc (yonedaEquiv.symm t.simplex) σ (yonedaEquiv.injective (by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ← square.edgeSnd_edge, h₁]
    exact t.d₀))
  have hma : a ≫ m = yonedaEquiv.symm t.simplex := sq.inl_desc _ _ _
  have hmb : b ≫ m = σ := sq.inr_desc _ _ _
  obtain ⟨hmono, hr⟩ := rlp_right sq j hj₀ hj₁ m (by rwa [hmb])
  have hcτ : square.cospan τ = j ≫ m := by
    refine horn₂₂.isPushout.hom_ext ?_ ?_
    · rw [square.ι_one_comp_cospan, reassoc_of% hj₀, hma]
      apply yonedaEquiv.injective
      rw [← square.edgeSnd_edge, h₂, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact t.d₁.symm
    · rw [square.ι_zero_comp_cospan, reassoc_of% hj₁, hmb]
      apply yonedaEquiv.injective
      rw [← square.edgeFst_edge, h₃, square.edgeFst_edge]
  rw [isPullbackSquare_iff_isLimit hcτ] at hτ
  obtain ⟨c, hc⟩ := app_surjective_of_rlp_monomorphisms hr _ (slice.objEquiv.symm
    ⟨square.coneIso.hom ≫ τ, (square.cospan_def _).symm.trans hcτ⟩)
  rw [← hc, ← slice.isLimit_iff_of_rlp_map j _ hr] at hτ
  have hcv : join.map (𝟙 Δ[0]) j ≫ (slice.objEquiv c).val = square.coneIso.hom ≫ τ := by
    have := congrArg (fun x ↦ (slice.objEquiv x).val) hc
    dsimp only at this
    rwa [slice.objEquiv_map_app_coe, Equiv.apply_symm_apply, Category.comp_id] at this
  let s : Δ[1] ⊗ Δ[1] ⟶ C :=
    square.coneIso.inv ≫ join.map (𝟙 Δ[0]) i ≫ (slice.objEquiv c).val
  have hs : join.map (𝟙 Δ[0]) i ≫ (slice.objEquiv c).val = square.coneIso.hom ≫ s := by
    simp [s]
  have hcs : square.cospan s = i ≫ m := by
    rw [square.cospan_def, ← hs, join.inr_map_assoc, (slice.objEquiv c).property]
  refine ⟨s, ?_, ?_, ?_, (slice.isLimit_iff_isPullbackSquare
    (leftAnodyneExtensions_left sq i hi₀ hi₁) c s hs).1 hτ⟩
  · rw [square.edgeSnd_edge, ← square.ι_one_comp_cospan, hcs, reassoc_of% hi₀, hma,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact t.d₂
  · rw [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hcs, reassoc_of% hi₁, hmb,
      ← square.edgeFst_edge]
  · rw [edgeFst_zero_eq, edgeFst_zero_eq, ← hs, ← hcv, ← join.map_comp_assoc,
      ← join.map_comp_assoc, Category.assoc, Category.assoc, hi₀, hj₀]
    rw [reassoc_of% δ_one_δ_two]

/-! ### Edges admitting base changes -/

/-- An edge `f` admits base changes in a class `F` of edges if every edge `g` with the same target
has a pullback along `f`, and the base change of `f` along `g` lies in `F`. -/
@[expose] def AdmitsBaseChange (F : Set (C _⦋1⦌)) (f : C _⦋1⦌) : Prop :=
  ∀ g : C _⦋1⦌, C.δ 0 g = C.δ 0 f → ∃ s : Δ[1] ⊗ Δ[1] ⟶ C, (square.edgeSnd s 1).edge = g ∧
    (square.edgeFst s 1).edge = f ∧ (square.edgeFst s 0).edge ∈ F ∧ IsPullbackSquare s

namespace AdmitsBaseChange

variable {F : Set (C _⦋1⦌)}

/-- If `F` is closed under composition, the edges admitting base changes in `F` are closed under
composition. -/
lemma comp (hF : ∀ {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z},
      Edge.CompStruct f g h → f.edge ∈ F → g.edge ∈ F → h.edge ∈ F)
    {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (t : Edge.CompStruct f g h) (hf : AdmitsBaseChange F f.edge)
    (hg : AdmitsBaseChange F g.edge) : AdmitsBaseChange F h.edge := by
  intro k hk
  obtain ⟨σ, hσ₁, hσ₂, hσF, hσ⟩ := hg k (by rw [hk, h.tgt_eq, g.tgt_eq])
  obtain ⟨τ, hτ₁, hτ₂, hτF, hτ⟩ := hf (square.edgeSnd σ 0).edge (by
    rw [(square.edgeSnd σ 0).tgt_eq, ← (square.edgeFst σ 1).src_eq, hσ₂, g.src_eq, f.tgt_eq])
  obtain ⟨p, h₂, h₀, hs⟩ := rectangle.exists_of_squares_of_compStruct 1 τ σ hτ₁ hτ₂ hσ₂ t
  refine ⟨rectangle.face 1 ≫ p, ?_, ?_, ?_,
    (rectangle.isPullbackSquare_paste_horiz_iff p (by rwa [h₀])).1 (by rwa [h₂])⟩
  · rw [rectangle.edgeSnd_face_one_one_edge, h₀, hσ₁]
  · rw [rectangle.edgeFst_face_edge, hs]
    exact t.d₁
  · rw [← h₀] at hσF
    rw [← h₂] at hτF
    have hv : square.vertex (rectangle.face 0 ≫ p) 0 0 =
        square.vertex (rectangle.face 2 ≫ p) 1 0 := by
      have e : (0 : Fin 3).succAbove 0 = (2 : Fin 3).succAbove 1 := by decide
      rw [rectangle.vertex_face, rectangle.vertex_face, e]
    let r := rectangle.compStruct p 0
      (f := (square.edgeFst (rectangle.face 2 ≫ p) 0).ofEq rfl rfl)
      (g := (square.edgeFst (rectangle.face 0 ≫ p) 0).ofEq hv rfl)
      (h := (square.edgeFst (rectangle.face 1 ≫ p) 0).ofEq
        (rectangle.vertex_face_one_zero p 0) (rectangle.vertex_face_one_one p 0))
      (Edge.ofEq_edge _ _ _).symm (Edge.ofEq_edge _ _ _).symm (Edge.ofEq_edge _ _ _).symm
    exact Set.mem_of_eq_of_mem (Edge.ofEq_edge _ (rectangle.vertex_face_one_zero p 0)
        (rectangle.vertex_face_one_one p 0)).symm
      (hF r (Set.mem_of_eq_of_mem (Edge.ofEq_edge _ _ _) hτF)
        (Set.mem_of_eq_of_mem (Edge.ofEq_edge _ _ _) hσF))

/-- A base change of an edge admitting base changes in `F` admits base changes in `F`. -/
lemma of_isPullbackSquare {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    (h : AdmitsBaseChange F (square.edgeFst σ 1).edge) :
    AdmitsBaseChange F (square.edgeFst σ 0).edge := by
  intro k hk
  let g : C.Edge (C.δ 1 k) (square.vertex σ 1 0) :=
    Edge.mk k rfl (hk.trans (square.edgeFst σ 0).tgt_eq)
  obtain ⟨g', ⟨t⟩⟩ := g.exists_compStruct (square.edgeSnd σ 1)
  obtain ⟨τ, h₁, h₂, h₃, hτ⟩ := h g'.edge (by rw [g'.tgt_eq, (square.edgeFst σ 1).tgt_eq])
  obtain ⟨s, h₁', h₂', h₃', hs⟩ := hσ.exists_isPullbackSquare_left hτ t rfl h₁ h₂
  exact ⟨s, h₁', h₂', h₃' ▸ h₃, hs⟩

/-- An equivalence admits base changes in any class containing the equivalences. -/
lemma of_isEquivalence (hF : ∀ {x y : C _⦋0⦌} (e : C.Edge x y), e.IsEquivalence → e.edge ∈ F)
    {x y : C _⦋0⦌} {f : C.Edge x y} (hf : f.IsEquivalence) : AdmitsBaseChange F f.edge := by
  intro g hg
  let g' : C.Edge (C.δ 1 g) y := Edge.mk g rfl (hg.trans f.tgt_eq)
  obtain ⟨s, h₁, h₂, hs⟩ := g'.exists_isPullbackSquare f fun q hq ↦
    slice.exists_isLimit_horn₂₂_of_isEquivalence q
      ((Edge.isEquivalence_iff_of_edge_eq (by simpa using hq)).2 hf)
  exact ⟨s, h₁, h₂, hF _ ((square.isPullbackSquare_iff_isEquivalence s
    ((Edge.isEquivalence_iff_of_edge_eq h₂).2 hf)).1 hs), hs⟩

end AdmitsBaseChange

end SSet
