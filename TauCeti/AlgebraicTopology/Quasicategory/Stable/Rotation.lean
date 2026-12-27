/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.LoopFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Monotone

/-!
# Taking fibres three times is looping

Let `C` be a quasicategory with a zero vertex and pullbacks. The fibre of the edge from the fibre of
`g : y ⟶ z` to `y` is a loop object of `z`. Hence taking the fibre of an edge three times is looping
in the quasicategory of edges of `C`, up to a transposition. If looping is an equivalence of `C`,
then it is one of the edges of `C`, and by the two-out-of-six property taking fibres is an
equivalence.

## Main results

* `SSet.IsLoopSq.flip`: the transpose of a loop square is a loop square.
* `SSet.fiberSquares.isCatEquiv_fiber`: if looping is an equivalence, then the functor taking a
  fibre square to its edge from `(0, 0)` to `(1, 0)` is an equivalence.

## References

* J. Lurie, *Higher Algebra*, Section 1.1.2 and Corollary 1.4.2.27.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite MorphismProperty

namespace SSet

namespace rectangle

open prodStdSimplex

private lemma yonedaEquiv_lift_ofMonotone {n : ℕ} (f : Fin 2 × Fin 2 →o Fin 3)
    (a b : Δ[n] ⟶ (Δ[1] : SSet.{u})) (t : Fin (n + 1)) :
    yonedaEquiv (lift a b ≫ ofMonotone f) t = f (yonedaEquiv a t, yonedaEquiv b t) :=
  (rfl)

/-- The columns `{0, 2}` for `t = 0` and `{1, 2}` for `t = 1`. -/
private noncomputable def slideRight : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  ofMonotone ⟨fun x ↦ if x.1 = 0 then x.2.castSucc else 2, by decide⟩

/-- The columns `{0, 1}` for `t = 0` and `{0, 2}` for `t = 1`. -/
private noncomputable def slideOut : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  ofMonotone ⟨fun x ↦ if x.1 = 0 then 0 else x.2.succ, by decide⟩

private lemma inclFst_slideRight (b : Fin 2) :
    square.inclFst b ≫ slideRight.{u} = stdSimplex.δ b.rev.castSucc := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [slideRight, yonedaEquiv_lift_ofMonotone]
  fin_cases b <;> fin_cases t <;> rfl

private lemma inclFst_slideOut (b : Fin 2) :
    square.inclFst b ≫ slideOut.{u} = stdSimplex.δ b.rev.succ := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [slideOut, yonedaEquiv_lift_ofMonotone]
  fin_cases b <;> fin_cases t <;> rfl

private lemma inclSnd_slideRight_zero :
    square.inclSnd 0 ≫ slideRight.{u} = stdSimplex.δ 2 := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [slideRight, yonedaEquiv_lift_ofMonotone]
  fin_cases t <;> rfl

private lemma inclSnd_slideRight_one :
    square.inclSnd 1 ≫ slideRight.{u} = const (stdSimplex.const 2 2 _) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [slideRight, yonedaEquiv_lift_ofMonotone]
  fin_cases t <;> rfl

private lemma inclSnd_slideOut_zero :
    square.inclSnd 0 ≫ slideOut.{u} = const (stdSimplex.const 2 0 _) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [slideOut, yonedaEquiv_lift_ofMonotone]
  fin_cases t <;> rfl

private lemma inclSnd_slideOut_one :
    square.inclSnd 1 ≫ slideOut.{u} = stdSimplex.δ 0 := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  rw [slideOut, yonedaEquiv_lift_ofMonotone]
  fin_cases t <;> rfl

variable {E : SSet.{u}}

/-- The family of squares cut out of a rectangle by a family `m` of pairs of columns. -/
private noncomputable def sweep (m : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2]) (R : Δ[2] ⊗ Δ[1] ⟶ E) :
    Δ[1] ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj E :=
  curry (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ m) (fst _ _ ≫ snd _ _) ≫ R)

private lemma ihomObj₀Equiv_sweep_app (m : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2])
    (R : Δ[2] ⊗ Δ[1] ⟶ E) (t : Fin 2) :
    ihomObj₀Equiv _ _ ((sweep m R).app _ (stdSimplex.const 1 t _)) =
      ((square.inclFst t ≫ m) ⊗ₘ 𝟙 _) ≫ R := by
  rw [ihomObj₀Equiv_app, sweep, uncurry_curry, ← Category.assoc]
  congr 1

private lemma sweep_evalAt (m : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2])
    (R : Δ[2] ⊗ Δ[1] ⟶ E) (a b : Fin 2) :
    sweep m R ≫ evalAt ((square.inclFst b).app _ (stdSimplex.const 1 a _)) E =
      lift (square.inclSnd a ≫ m) (const (stdSimplex.const 1 b _)) ≫ R := by
  rw [sweep, curry_evalAt, ← Category.assoc]
  congr 1

private lemma lift_δ_const (R : Δ[2] ⊗ Δ[1] ⟶ E) (i : Fin 3) (b : Fin 2) :
    lift (stdSimplex.δ i) (const (stdSimplex.const 1 b _)) ≫ R =
      square.inclFst b ≫ face i ≫ R := by
  rw [face_def, lift_map_assoc, Category.id_comp, Category.comp_id]

private lemma lift_const_const {X : SSet.{u}} (R : Δ[2] ⊗ Δ[1] ⟶ E) (a : Fin 3) (b : Fin 2) :
    lift (const (X := X) (stdSimplex.const 2 a _)) (const (stdSimplex.const 1 b _)) ≫ R =
      const (vertex R a b) := by
  have h (Y : SSet.{u}) : lift (const (X := Y) (stdSimplex.const 2 a (op ⦋0⦌)))
      (const (stdSimplex.const 1 b _)) =
        const (show (Δ[2] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ from
          (stdSimplex.const 2 a _, stdSimplex.const 1 b _)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, const_comp]; rfl
    · rw [lift_snd, const_comp]; rfl
  rw [h, vertex_def, h, const_comp, const_comp, yonedaEquiv_const]

private lemma const_comp_inclSnd (τ : Δ[1] ⊗ Δ[1] ⟶ E) (a b : Fin 2) :
    (square.inclSnd a ≫ τ).app _ (stdSimplex.const 1 b _) = square.vertex τ a b := by
  rw [NatTrans.comp_app_apply, ← square.inclFst_app_const, ← square.yonedaEquiv_lift_δ_δ,
    ← yonedaEquiv_comp, ← square.vertex_def]

private lemma const_comp_inclFst (τ : Δ[1] ⊗ Δ[1] ⟶ E) (a b : Fin 2) :
    (square.inclFst b ≫ τ).app _ (stdSimplex.const 1 a _) = square.vertex τ a b := by
  rw [NatTrans.comp_app_apply, ← square.yonedaEquiv_lift_δ_δ,
    ← yonedaEquiv_comp, ← square.vertex_def]

private lemma σ_zero_comp_δ (a : Fin 2) :
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ.{u} a.rev = const (stdSimplex.const 1 a _) := by
  rw [← stdSimplex.const_const_eq_δ_rev, comp_const]

private lemma δ_two_comp_σ_one : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  fin_cases t <;> rfl

private lemma δ_one_comp_σ_one : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  fin_cases t <;> rfl

private lemma δ_one_comp_σ_zero : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
    𝟙 _ := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  fin_cases t <;> rfl

private lemma δ_zero_comp_σ_zero : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
    𝟙 _ := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  fin_cases t <;> rfl

private lemma δ_two_comp_σ_zero : 
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  fin_cases t <;> rfl

private lemma δ_zero_comp_σ_one : 
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦ ?_
  fin_cases t <;> rfl

private lemma δ_rev_comp_δ_one (t : Fin 2) : stdSimplex.δ.{u} t.rev ≫ stdSimplex.δ (1 : Fin 3) =
    stdSimplex.δ t.rev ≫ stdSimplex.δ (if t = 0 then 2 else 0) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun j ↦ ?_
  fin_cases j
  fin_cases t <;> rfl

private lemma yonedaEquiv_δ_rev_comp {X : SSet.{u}} (G : Δ[1] ⟶ X) (t : Fin 2) :
    yonedaEquiv (stdSimplex.δ t.rev ≫ G) = G.app _ (stdSimplex.const 1 t _) := by
  rw [yonedaEquiv_comp]
  congr 1
  refine stdSimplex.ext _ _ fun j ↦ ?_
  fin_cases j
  fin_cases t <;> rfl

/-- The vertices `(0, 0)` and `(1, 1)` of the square. -/
private noncomputable def diag : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := ∂Δ[1].ι ≫ lift (𝟙 _) (𝟙 _)

private instance : Mono diag.{u} := by
  have : Mono (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])) := mono_of_mono_fac (lift_fst _ _)
  unfold diag
  infer_instance

private lemma diag_app (j : Fin 2) : diag.app _ (boundary.vertex 0 j) =
    (square.inclFst.{u} j).app _ (stdSimplex.const 1 j _) := by
  have h : ∂Δ[1].ι.app _ (boundary.vertex.{u} 0 j) = stdSimplex.const 1 j _ :=
    boundary.vertex_val _ _
  rw [diag, NatTrans.comp_app_apply, h]
  refine Prod.ext rfl (stdSimplex.ext _ _ fun t ↦ ?_)
  fin_cases t
  rfl

variable [Quasicategory E]

/-- Two composable edges in the quasicategory of squares have a composite whose values at the
vertices `(0, 0)` and `(1, 1)` are prescribed, when the second, respectively the first edge is
constant there. -/
private lemma exists_composite {Γ Γ' : Δ[1] ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj E} {e₀ e₁ : Δ[1] ⟶ E}
    (hw : stdSimplex.δ 0 ≫ Γ = stdSimplex.δ 1 ≫ Γ')
    (hΓ₀ : Γ ≫ evalAt ((square.inclFst 0).app _ (stdSimplex.const 1 0 _)) E = e₀)
    (hΓ₁ : Γ ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) E =
      stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e₁)
    (hΓ'₀ : Γ' ≫ evalAt ((square.inclFst 0).app _ (stdSimplex.const 1 0 _)) E =
      stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e₀)
    (hΓ'₁ : Γ' ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) E = e₁) :
    ∃ G : Δ[1] ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj E,
      G.app (op ⦋0⦌) (stdSimplex.const 1 0 _) = Γ.app _ (stdSimplex.const 1 0 _) ∧
      G.app (op ⦋0⦌) (stdSimplex.const 1 1 _) = Γ'.app _ (stdSimplex.const 1 1 _) ∧
      G ≫ evalAt ((square.inclFst 0).app _ (stdSimplex.const 1 0 _)) E = e₀ ∧
      G ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) E = e₁ := by
  let b := ihomBoundaryOne (stdSimplex.σ 1 ≫ e₀) (stdSimplex.σ 0 ≫ e₁)
  have hb₀ : b ≫ evalAt (boundary.vertex 0 0) E = stdSimplex.σ 1 ≫ e₀ :=
    ihomBoundaryOne_evalAt_zero _ _
  have hb₁ : b ≫ evalAt (boundary.vertex 0 1) E = stdSimplex.σ 0 ≫ e₁ :=
    ihomBoundaryOne_evalAt_one _ _
  have h2 : ((Γ ≫ (pre diag).app E) = stdSimplex.δ 2 ≫ b) := by
    refine hom_ext_ihom_boundary_one fun j ↦ ?_
    rw [Category.assoc, pre_app_comp_evalAt, diag_app, Category.assoc]
    fin_cases j
    · refine hΓ₀.trans (Eq.trans ?_ (congrArg (stdSimplex.δ 2 ≫ ·) hb₀).symm)
      rw [← Category.assoc, δ_two_comp_σ_one, Category.id_comp]
    · refine hΓ₁.trans (Eq.trans ?_ (congrArg (stdSimplex.δ 2 ≫ ·) hb₁).symm)
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₁) δ_two_comp_σ_zero.symm)).trans
        (Category.assoc _ _ _)
  have h0 : ((Γ' ≫ (pre diag).app E) = stdSimplex.δ 0 ≫ b) := by
    refine hom_ext_ihom_boundary_one fun j ↦ ?_
    rw [Category.assoc, pre_app_comp_evalAt, diag_app, Category.assoc]
    fin_cases j
    · refine hΓ'₀.trans (Eq.trans ?_ (congrArg (stdSimplex.δ 0 ≫ ·) hb₀).symm)
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₀) δ_zero_comp_σ_one.symm)).trans
        (Category.assoc _ _ _)
    · refine hΓ'₁.trans (Eq.trans ?_ (congrArg (stdSimplex.δ 0 ≫ ·) hb₁).symm)
      rw [← Category.assoc, δ_zero_comp_σ_zero, Category.id_comp]
  have sq : CommSq (horn₂₁.isPushout.desc Γ Γ' hw) Λ[2, 1].ι ((pre diag).app E) b := ⟨by
    refine horn₂₁.isPushout.hom_ext ?_ ?_
    · rw [horn₂₁.isPushout.inl_desc_assoc, horn.ι_ι_assoc, h2]
    · rw [horn₂₁.isPushout.inr_desc_assoc, horn.ι_ι_assoc, h0]⟩
  have := mem_innerFibrations ((pre diag).app E) _
    (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l, Λ[2, 1].ι ≫ l = horn₂₁.isPushout.desc Γ Γ' hw ∧
    l ≫ (pre diag).app E = b := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hl₀ : stdSimplex.δ 2 ≫ l = Γ := by
    rw [← horn₂₁.isPushout.inl_desc Γ Γ' hw, ← hl₁, horn.ι_ι_assoc]
  have hl₀' : stdSimplex.δ 0 ≫ l = Γ' := by
    rw [← horn₂₁.isPushout.inr_desc Γ Γ' hw, ← hl₁, horn.ι_ι_assoc]
  refine ⟨stdSimplex.δ 1 ≫ l, ?_, ?_, ?_, ?_⟩
  · rw [← yonedaEquiv_δ_rev_comp, ← yonedaEquiv_δ_rev_comp, ← Category.assoc, δ_rev_comp_δ_one,
      ite_eq_left rfl, Category.assoc, hl₀]
  · rw [← yonedaEquiv_δ_rev_comp, ← yonedaEquiv_δ_rev_comp, ← Category.assoc, δ_rev_comp_δ_one,
      ite_eq_right (by decide), Category.assoc, hl₀']
  · rw [← diag_app, ← pre_app_comp_evalAt, Category.assoc, reassoc_of% hl₂, hb₀, ← Category.assoc,
      δ_one_comp_σ_one, Category.id_comp]
  · rw [← diag_app, ← pre_app_comp_evalAt, Category.assoc, reassoc_of% hl₂, hb₁, ← Category.assoc,
      δ_one_comp_σ_zero, Category.id_comp]

/-- **Three successive squares.** Let `τ₀`, `τ₁`, `τ₂` be squares in a quasicategory such that the
right edge of each is the top edge of the next. Then the outer square of the rectangle on `τ₀` and
the transpose of `τ₁` maps to the outer square of the rectangle on the transposes of `τ₁` and of
`τ₂`, by the top edge of `τ₀` at the vertex `(0, 0)` and by the right edge of `τ₂` at the vertex
`(1, 1)`. -/
theorem exists_edge_of_squares {τ₀ τ₁ τ₂ : Δ[1] ⊗ Δ[1] ⟶ E}
    (h₀₁ : square.inclSnd 1 ≫ τ₀ = square.inclFst 0 ≫ τ₁)
    (h₁₂ : square.inclSnd 1 ≫ τ₁ = square.inclFst 0 ≫ τ₂) :
    ∃ (R R' : Δ[2] ⊗ Δ[1] ⟶ E) (G : Δ[1] ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj E),
      face 2 ≫ R = τ₀ ∧ face 0 ≫ R = (β_ _ _).hom ≫ τ₁ ∧
      face 2 ≫ R' = τ₁ ∧ face 0 ≫ R' = (β_ _ _).hom ≫ τ₂ ∧
      ihomObj₀Equiv _ _ (G.app _ (stdSimplex.const 1 0 _)) = face 1 ≫ R ∧
      ihomObj₀Equiv _ _ (G.app _ (stdSimplex.const 1 1 _)) = (β_ _ _).hom ≫ face 1 ≫ R' ∧
      G ≫ evalAt ((square.inclFst 0).app _ (stdSimplex.const 1 0 _)) E = square.inclFst 0 ≫ τ₀ ∧
      G ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) E =
        square.inclSnd 1 ≫ τ₂ := by
  have hflip (σ : Δ[1] ⊗ Δ[1] ⟶ E) (a : Fin 2) :
      square.inclSnd a ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ = square.inclFst a ≫ σ := by
    rw [← Category.assoc, lift_braiding_hom]
  have hR {σ τ : Δ[1] ⊗ Δ[1] ⟶ E} (h : square.inclSnd 1 ≫ σ = square.inclFst 0 ≫ τ) :
      ∃ p : Δ[2] ⊗ Δ[1] ⟶ E, face 2 ≫ p = σ ∧ face 0 ≫ p = (β_ _ _).hom ≫ τ := by
    refine exists_of_squares σ _ ((square.δ_rev_tensorHom_id_comp_eq_iff σ _ 1 0).2 ?_)
    rw [square.edgeSnd_flip_edge, square.edgeSnd_edge, square.edgeFst_edge]
    exact congrArg yonedaEquiv h
  obtain ⟨R, hR₂, hR₀⟩ := hR h₀₁
  obtain ⟨R', hR'₂, hR'₀⟩ := hR h₁₂
  have hβ (a b : Fin 2) : (β_ (Δ[1] : SSet.{u}) Δ[1]).hom.app (op ⦋0⦌)
      ((square.inclFst b).app _ (stdSimplex.const 1 a _)) =
        (square.inclFst a).app _ (stdSimplex.const 1 b _) := by
    rw [← NatTrans.comp_app_apply, lift_braiding_hom, ← square.inclFst_app_const]
  let Γ := sweep slideRight R
  let Γ' := sweep slideOut R' ≫ (pre (β_ (Δ[1] : SSet.{u}) Δ[1]).hom).app E
  -- The two edges, and the degenerate `2`-simplices prescribing their composite at the vertices
  -- `(0, 0)` and `(1, 1)`.
  let e₀ := square.inclFst 0 ≫ τ₀
  let e₁ := square.inclSnd 1 ≫ τ₂
  have hΓ₀ : Γ ≫ evalAt ((square.inclFst 0).app _ (stdSimplex.const 1 0 _)) E = e₀ := by
    rw [sweep_evalAt, inclSnd_slideRight_zero, lift_δ_const, hR₂]
  have hΓ₁ : Γ ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) E =
      stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e₁ := by
    have hσ := σ_zero_comp_δ.{u} 0
    refine (sweep_evalAt _ _ _ _).trans (Eq.trans ?_
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₁) hσ)).symm)
    rw [inclSnd_slideRight_one, lift_const_const, const_comp, const_comp_inclSnd,
      ← const_comp_inclFst, ← h₁₂, const_comp_inclSnd]
    congr 1
    have := vertex_face R 0 1 1
    rw [hR₀, square.vertex_flip] at this
    exact this.symm
  have hΓ'₀ : Γ' ≫ evalAt ((square.inclFst 0).app _ (stdSimplex.const 1 0 _)) E =
      stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e₀ := by
    have hσ := σ_zero_comp_δ.{u} 1
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₀) hσ)).symm
    rw [Category.assoc, pre_app_comp_evalAt, hβ, sweep_evalAt, inclSnd_slideOut_zero,
      lift_const_const, const_comp, const_comp_inclFst, ← const_comp_inclSnd, h₀₁,
      const_comp_inclFst]
    congr 1
    have := vertex_face R' 2 0 0
    rw [hR'₂] at this
    exact this.symm
  have hΓ'₁ : Γ' ≫ evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 1 _)) E = e₁ := by
    rw [Category.assoc, pre_app_comp_evalAt, hβ, sweep_evalAt, inclSnd_slideOut_one,
      lift_δ_const, hR'₀, ← hflip, ← Category.assoc (β_ _ _).hom, SymmetricCategory.symmetry,
      Category.id_comp]
  have hG' (t : Fin 2) : ihomObj₀Equiv _ _ (Γ'.app _ (stdSimplex.const 1 t _)) =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ ((square.inclFst t ≫ slideOut) ⊗ₘ 𝟙 _) ≫ R' := by
    obtain ⟨g, hg⟩ := (ihomObj₀Equiv _ _).symm.surjective
      ((sweep slideOut R').app _ (stdSimplex.const 1 t _))
    rw [NatTrans.comp_app_apply, ← hg, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply,
      ← ihomObj₀Equiv_sweep_app, ← hg, Equiv.apply_symm_apply]
  have hw : stdSimplex.δ 0 ≫ Γ = stdSimplex.δ 1 ≫ Γ' := by
    apply yonedaEquiv.injective
    refine (yonedaEquiv_δ_rev_comp Γ 1).trans (Eq.trans ?_ (yonedaEquiv_δ_rev_comp Γ' 0).symm)
    apply (ihomObj₀Equiv _ _).injective
    rw [ihomObj₀Equiv_sweep_app, inclFst_slideRight, hG', inclFst_slideOut]
    have h₀ : (Fin.rev (1 : Fin 2)).castSucc = 0 := rfl
    have h₂ : (Fin.rev (0 : Fin 2)).succ = 2 := rfl
    rw [h₀, h₂, ← face_def, ← face_def, hR₀, hR'₂]
  obtain ⟨G, hG₀, hG₁, hG₂, hG₃⟩ := exists_composite hw hΓ₀ hΓ₁ hΓ'₀ hΓ'₁
  refine ⟨R, R', G, hR₂, hR₀, hR'₂, hR'₀, ?_, ?_, hG₂, hG₃⟩
  · have h₀ : (Fin.rev (0 : Fin 2)).castSucc = 1 := rfl
    rw [hG₀, ihomObj₀Equiv_sweep_app, inclFst_slideRight, h₀, ← face_def]
  · have h₀ : (Fin.rev (1 : Fin 2)).succ = 1 := rfl
    rw [hG₁, hG', inclFst_slideOut, h₀, ← face_def]

end rectangle

section

variable {C : SSet.{u}} [Quasicategory C]

omit [Quasicategory C] in
/-- The transpose of a loop square is a loop square. -/
lemma IsLoopSq.flip {τ : Δ[1] ⊗ Δ[1] ⟶ C} (h : IsLoopSq τ) : IsLoopSq ((β_ _ _).hom ≫ τ) where
  isZeroVertex := by rw [square.vertex_flip]; exact h.isZeroVertex'
  isPullbackSquare := (square.isPullbackSquare_flip_iff τ).2 h.isPullbackSquare
  isZeroVertex' := by rw [square.vertex_flip]; exact h.isZeroVertex

/-- The fibre of the edge from the fibre of an edge is a loop object of its target. -/
lemma IsFiberSq.isLoopSq_face_one {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C} (h : IsFiberSq τ) (h' : IsFiberSq τ')
    {p : Δ[2] ⊗ Δ[1] ⟶ C} (hp : rectangle.face 2 ≫ p = τ)
    (hp' : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ') : IsLoopSq (rectangle.face 1 ≫ p) where
  isZeroVertex := by rw [rectangle.vertex_face_one_zero, hp]; exact h.isZeroVertex
  isPullbackSquare := (rectangle.isPullbackSquare_paste_horiz_iff p
    (hp' ▸ (square.isPullbackSquare_flip_iff τ').2 h'.isPullbackSquare)).1 (hp ▸ h.isPullbackSquare)
  isZeroVertex' := by
    rw [rectangle.vertex_face_one_one, hp', square.vertex_flip]; exact h'.isZeroVertex

/-- A trivial fibration has a section. -/
lemma exists_section_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  have := hp (initial.to Y) (.infer_property _)
  exact ⟨(CommSq.mk (initial.hom_ext _ _) :
    CommSq (initial.to X) (initial.to Y) p (𝟙 Y)).lift, CommSq.fac_right _⟩

omit [Quasicategory C] in
/-- Functor simplicial sets have pointwise zero vertices. -/
lemma hasZeroVertex_ihom (h₀ : C.HasZeroVertex) (K : SSet.{u}) :
    ((ihom K).obj C).HasZeroVertex := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 h₀
  exact hasZeroVertex_iff.2 ⟨(ihomObj₀Equiv K C).symm (const o),
    isZeroVertex_of_forall_evalAt fun k ↦ by
      rw [evalAt_app_ihomObj₀Equiv_symm]
      simpa using ho⟩

/-- **Taking fibres is an equivalence when looping is.** Let `C` be a quasicategory with a zero
vertex and pullbacks. If looping is an equivalence of `C`, then sending a fibre square to its edge
from `(0, 0)` to `(1, 0)` is an equivalence. -/
theorem fiberSquares.isCatEquiv_fiber (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hΩ : IsCatEquiv (loopSquares.loop C)) : IsCatEquiv (fiber C) := by
  let X := (ihom (Δ[1] : SSet.{u})).obj C
  obtain ⟨s, hs⟩ := exists_section_of_rlp (rlp_base h₀ hC)
  let ρ : X ⟶ X := s ≫ fiber C
  -- The family of fibre squares of the edges in the family `g`.
  let sq (g : X ⟶ X) : Δ[1] ⊗ Δ[1] ⟶ (ihom X).obj C :=
    ihomSwapEquiv _ _ _ (g ≫ s ≫ (fiberSquares C).ι)
  have hsq₁ (g : X ⟶ X) : square.inclSnd 1 ≫ sq g = ihomSwapEquiv _ _ _ g := by
    rw [← ihomSwapEquiv_comp_pre_app, Category.assoc, Category.assoc, ← base_def, hs,
      Category.comp_id]
  have hsq₀ (g : X ⟶ X) : square.inclFst 0 ≫ sq g = ihomSwapEquiv _ _ _ (g ≫ ρ) := by
    rw [← ihomSwapEquiv_comp_pre_app, Category.assoc, Category.assoc, ← fiber_def]
  have hsq (g : X ⟶ X) (x : X _⦋0⦌) : IsFiberSq (sq g ≫ evalAt x C) := by
    rw [ihomSwapEquiv_evalAt]
    exact (mem_iff _).1 ((g ≫ s).app _ x).property
  obtain ⟨R, R', G, hR₂, hR₀, hR'₂, hR'₀, hG₀, hG₁, hG₂, hG₃⟩ :=
    rectangle.exists_edge_of_squares (τ₀ := sq (ρ ≫ ρ)) (τ₁ := sq ρ) (τ₂ := sq (𝟙 X))
      (by rw [hsq₁, hsq₀]) (by rw [hsq₁, hsq₀, Category.id_comp])
  -- Read `G` as a family of squares in `Fun(Δ[1], C)` indexed by `Fun(Δ[1], C)`.
  let G' : Δ[1] ⊗ Δ[1] ⟶ (ihom X).obj X :=
    ihomSwapEquiv _ _ _ G ≫ (ihomCompIhomIso X Δ[1]).hom.app C
  let g : X ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj X := ihomSwapEquiv _ _ _ G'
  have hg (v : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
      g ≫ evalAt v X = ihomSwapEquiv _ _ _ (G ≫ evalAt v _) := by
    have h : (ihomSwapEquiv _ _ _ G).app _ v = (ihomObj₀Equiv _ _).symm (G ≫ evalAt v _) := by
      rw [← ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.symm_apply_apply]
    rw [ihomSwapEquiv_evalAt, NatTrans.comp_app_apply, h,
      ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
  have hgl (x : X _⦋0⦌) : IsLoopSq (ihomObj₀Equiv _ _ (g.app _ x)) := by
    refine .of_forall_evalAt fun j ↦ ?_
    have : ihomObj₀Equiv _ _ (g.app _ x) ≫ evalAt j C =
        ihomObj₀Equiv _ _ (G.app _ j) ≫ evalAt x C := by
      rw [ihomObj₀Equiv_ihomSwapEquiv_app, ← ihomSwapEquiv_evalAt G j, Category.assoc,
        Category.assoc]
      exact congrArg (_ ≫ ·) (ihomCompIhomIso_hom_app_evalAt_evalAt x j)
    rw [this]
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    fin_cases j
    · refine (congrArg (fun f ↦ IsLoopSq (f ≫ evalAt x C)) hG₀).mpr ?_
      rw [Category.assoc]
      exact (hsq (ρ ≫ ρ) x).isLoopSq_face_one (hsq ρ x) (by rw [← hR₂, Category.assoc])
        (by rw [← Category.assoc, hR₀, Category.assoc])
    · refine (congrArg (fun f ↦ IsLoopSq (f ≫ evalAt x C)) hG₁).mpr ?_
      rw [Category.assoc, Category.assoc]
      exact ((hsq ρ x).isLoopSq_face_one (hsq (𝟙 X) x) (by rw [← hR'₂, Category.assoc])
        (by rw [← Category.assoc, hR'₀, Category.assoc])).flip
  let γ : X ⟶ (loopSquares X : SSet) := loopSquares.lift g hgl
  have hγ₁ : γ ≫ loopSquares.base X = 𝟙 X := by
    rw [loopSquares.base_def, loopSquares.lift_ι_assoc, hg, hG₃, hsq₁, ← ihomSwapEquiv_symm,
      Equiv.symm_apply_apply]
  have hγ₀ : γ ≫ loopSquares.loop X = (ρ ≫ ρ) ≫ ρ := by
    rw [loopSquares.loop_def, loopSquares.lift_ι_assoc, hg, hG₂, hsq₀, ← ihomSwapEquiv_symm,
      Equiv.symm_apply_apply]
  -- So `ρ` is an equivalence, since its third power is a loop functor.
  have hbX := loopSquares.rlp_base (hasZeroVertex_ihom h₀ Δ[1])
    fun q ↦ slice.exists_isLimit_of_forall_evalAt fun x ↦ hC _
  have hγ : IsCatEquiv γ := (IsCatEquiv.of_rlp hbX).of_comp_right (hγ₁ ▸ .id X)
  have h₃ : IsCatEquiv ((ρ ≫ ρ) ≫ ρ) :=
    hγ₀ ▸ hγ.comp (loopSquares.isCatEquiv_loop_ihom h₀ hC hbX hΩ)
  have hρ : IsCatEquiv ρ := IsCatEquiv.of_comp_of_comp (f := ρ ≫ ρ) (g := ρ) (h := ρ ≫ ρ) h₃
    (by rwa [← Category.assoc])
  exact ((IsCatEquiv.of_rlp (rlp_base h₀ hC)).of_comp_right (f := s) (hs ▸ .id X)).of_comp_left hρ

end

end SSet
