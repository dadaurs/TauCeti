/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Diagonal
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Reindex
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Inert
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Cartesian

/-!
# Maps out of constant tuples

Let `c` be an object of `C`, and `β : ⟨n⟩ ⟶ ⟨m⟩` a map of finite pointed sets which sends only the
basepoint to the basepoint. It gives a map `(c, …, c) ⟶ (c, …, c)` of constant tuples, and every map
of tuples `g` from the first one over a composite `γ ≫ β` factors through it by a map over `γ` with
the same components as `g` (`SSet.tuple.exists_compStruct_constantEdge`). For example, a map from
`(c)` to a tuple factors through the diagonal `(c) ⟶ (c, c)`, as soon as the entries of the tuple
are distributed on the two copies of `c`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti

namespace SSet.tuple

open finPointedOp

variable {C : SSet.{u}} {m n k : FinPointed.{u}}

private lemma isValid_iff_lt {l : finPointedOp.{u} _⦋0⦌} {a : ℕ} :
    IsValid l a ↔ a < (nerveEquiv l).unop.len + 1 := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective l
  exact isValid_mk₀_iff

section

variable (β : n ⟶ m) (γ : k ⟶ n)

/-- The composable maps `β` and `γ`. -/
private abbrev base₂ : finPointedOp.{u} _⦋2⦌ := ComposableArrows.mk₂ β.op γ.op

private lemma δ_base₂ : finPointedOp.δ 2 (base₂ β γ) = (nerve.edgeMk β.op).edge ∧
    finPointedOp.δ 0 (base₂ β γ) = (nerve.edgeMk γ.op).edge ∧
    finPointedOp.δ 1 (base₂ β γ) = (nerve.edgeMk (γ ≫ β).op).edge :=
  ⟨ComposableArrows.ext₁ rfl rfl rfl, ComposableArrows.ext₁ rfl rfl rfl,
    ComposableArrows.ext₁ rfl rfl rfl⟩

/-- The number of an element after collapsing the edge `0 → 1` of `Δ[2]`. -/
private noncomputable def num₂ (v : (Δ[2] : SSet.{u}) _⦋0⦌) (a : ℕ) : ℕ :=
  if v 0 = 1 then β.act a else a

private lemma isReindexing_num₂ (hβ : ∀ a < n.len + 1, a ≠ 0 → β.act a ≠ 0)
    {G : (Δ[1] : SSet.{u}) ⟶ finPointedOp.{u}}
    (hG : G = yonedaEquiv.symm (nerve.edgeMk (γ ≫ β).op).edge) :
    IsReindexing G (stdSimplex.σ 0) (yonedaEquiv.symm (base₂ β γ)) (num₂ β) := by
  subst hG
  intro e a ha ha₀
  obtain ⟨i, j, hij, rfl⟩ : ∃ (i j : Fin 3) (h : i ≤ j), e = stdSimplex.edge 2 i j h :=
    ⟨e 0, e 1, stdSimplex.monotone_apply e (Fin.zero_le 1), stdSimplex.ext _ _ fun l ↦ by
      fin_cases l <;> rfl⟩
  have hT (a : ℕ) : edgeAct ((yonedaEquiv.symm (base₂ β γ)).app _ (stdSimplex.edge 2 i j hij)) a =
    act (n := op ⦋2⦌) (base₂ β γ) hij a := rfl
  have hv (a : ℕ) : edgeAct ((yonedaEquiv.symm (nerve.edgeMk (γ ≫ β).op).edge).app _
      ((stdSimplex.σ 0).app _ (stdSimplex.edge 2 i j hij))) a =
    act (n := op ⦋1⦌) (nerve.edgeMk (γ ≫ β).op).edge
      ((SimplexCategory.σ (0 : Fin 2)).toOrderHom.monotone hij) a := rfl
  have hv₀ (l : Fin 3) (a : ℕ) :
    IsValid ((yonedaEquiv.symm (base₂ β γ)).app _ (stdSimplex.obj₀Equiv.symm l)) a ↔
      a < (nerveEquiv ((yonedaEquiv.symm (base₂ β γ)).app _
        (stdSimplex.obj₀Equiv.symm l))).unop.len + 1 := isValid_iff_lt
  have h₀ : (Δ[2] : SSet.{u}).δ 0 (stdSimplex.edge 2 i j hij) = stdSimplex.obj₀Equiv.symm j :=
    stdSimplex.ext _ _ fun l ↦ by fin_cases l; rfl
  have h₁ : (Δ[2] : SSet.{u}).δ 1 (stdSimplex.edge 2 i j hij) = stdSimplex.obj₀Equiv.symm i :=
    stdSimplex.ext _ _ fun l ↦ by fin_cases l; rfl
  rw [h₀, hv₀] at ha
  rw [hT] at ha₀ ⊢
  rw [hv, h₀, h₁]
  have n₀ (a : ℕ) : num₂ β (stdSimplex.obj₀Equiv.symm 0) a = a := ite_eq_right (by decide)
  have n₁ (a : ℕ) : num₂ β (stdSimplex.obj₀Equiv.symm 1) a = β.act a := ite_eq_left rfl
  have n₂ (a : ℕ) : num₂ β (stdSimplex.obj₀Equiv.symm 2) a = a := ite_eq_right (by decide)
  have hlt {k l : FinPointed.{u}} (f : k ⟶ l) (a : ℕ) := FinPointed.Hom.act_lt f a
  fin_cases i <;> fin_cases j
  · change (𝟙 m : m ⟶ m).act a ≠ 0 at ha₀
    refine ⟨(congrArg _ (n₀ a)).trans (n₀ _).symm, ?_⟩
    exact (n₀ _).trans_ne ha₀
  · change β.act a ≠ 0 at ha₀
    refine ⟨(congrArg _ (n₁ a)).trans (.trans ?_ (n₀ _).symm), (n₀ _).trans_ne ha₀⟩
    exact FinPointed.act_id_of_lt (hlt _ _)
  · change (γ ≫ β).act a ≠ 0 at ha₀
    exact ⟨(congrArg _ (n₂ a)).trans (n₀ _).symm, (n₀ _).trans_ne ha₀⟩
  · exact absurd hij (by decide)
  · change (𝟙 n : n ⟶ n).act a ≠ 0 at ha₀
    change a < n.len + 1 at ha
    have ha' := FinPointed.act_id_of_lt (m := n) ha
    rw [ha'] at ha₀
    refine ⟨(congrArg _ (n₁ a)).trans (.trans ?_ (n₁ _).symm), (n₁ _).trans_ne ?_⟩
    · exact (FinPointed.act_id_of_lt (hlt _ _)).trans (congrArg β.act ha'.symm)
    · exact (congrArg β.act ha').trans_ne (hβ a ha ha₀)
  · change γ.act a ≠ 0 at ha₀
    refine ⟨(congrArg _ (n₂ a)).trans (.trans ?_ (n₁ _).symm), (n₁ _).trans_ne ?_⟩
    · exact FinPointed.act_comp _ _ _
    · exact hβ _ (hlt _ _) ha₀
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · change (𝟙 k : k ⟶ k).act a ≠ 0 at ha₀
    exact ⟨(congrArg _ (n₂ a)).trans (n₂ _).symm, (n₂ _).trans_ne ha₀⟩

end

/-- The values of a reindexed tuple are values of the given one. -/
private lemma exists_ev_reindex_eq {K P : SSet.{u}} {g : K ⟶ tuple C} {h : P ⟶ K}
    {b' : P ⟶ finPointedOp.{u}} {y : P _⦋0⦌ → ℕ → ℕ} (H : IsReindexing (g ≫ proj C) h b' y)
    {l : SimplexCategoryᵒᵖ} (s : P.obj l) (x : Fin (l.unop.len + 1) → ℕ)
    (hs : IsSection ((proj C).app l ((reindex H).app l s)) x) :
    ∃ z hz, ev ((reindex H).app l s) x hs = ev (g.app l (h.app l s)) z hz := by
  have hx : IsSection (b'.app l s) x := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (reindex_proj H) l) s
    exact Eq.mp (congrArg (IsSection · x) this) hs
  exact ⟨_, (H.elements.app l ⟨(s, x), hx⟩).property, ev_mk _ _ s x hs hx⟩

/-- The restriction of a constant simplex. -/
private lemma app_const {X : SSet.{u}} (G : (Δ[1] : SSet.{u}) ⟶ tuple C) (φ : X ⟶ Δ[1])
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) (hφ : φ = const v) {k : finPointedOp.{u} _⦋0⦌} {c : C _⦋0⦌}
    (hG : G.app _ v = (diagonalAt C k).app _ c) :
    φ ≫ G = const c ≫ diagonalAt C k := by
  rw [hφ, const_comp, const_comp, hG]

private lemma app_app_app_eq {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {G : Z ⟶ tuple C}
    {c : C _⦋0⦌} {k : finPointedOp.{u} _⦋0⦌} (h : f ≫ g ≫ G = const c ≫ diagonalAt C k)
    {l : SimplexCategoryᵒᵖ} (t : X.obj l) : G.app l (g.app l (f.app l t)) =
      (diagonal C).app l ((const c).app l t, (const k).app l t) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h l) t

private lemma app_eq_diagonal {X : SSet.{u}} {G : X ⟶ tuple C} {f : X ⟶ C}
    {g : X ⟶ finPointedOp.{u}} (h : G = lift f g ≫ diagonal C) {l : SimplexCategoryᵒᵖ}
    (t : X.obj l) : G.app l t = (diagonal C).app l (f.app l t, g.app l t) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h l) t

variable {c : C _⦋0⦌} {W : (tuple C) _⦋0⦌}

/-- **Maps out of a constant tuple factor through constant tuples.** -/
theorem exists_compStruct_constantEdge (β : n ⟶ m) (hβ : ∀ a < n.len + 1, a ≠ 0 → β.act a ≠ 0)
    (γ : k ⟶ n)
    (g : (tuple C).Edge ((diagonalAt C (ComposableArrows.mk₀ (op m))).app _ c) W)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk (γ ≫ β).op).edge) :
    ∃ h : (tuple C).Edge ((diagonalAt C (ComposableArrows.mk₀ (op n))).app _ c) W,
      (proj C).app _ h.edge = (nerve.edgeMk γ.op).edge ∧
        Nonempty (Edge.CompStruct (constantEdge c β) h g) ∧
          ∀ a ha ha', component h.edge a ha = component g.edge a ha' := by
  let G : (Δ[1] : SSet.{u}) ⟶ tuple C := yonedaEquiv.symm g.edge
  have hG : G ≫ proj C = yonedaEquiv.symm (nerve.edgeMk (γ ≫ β).op).edge := by
    rw [yonedaEquiv_symm_comp, hg]
  have H := isReindexing_num₂ β γ hβ hG
  let F := reindex H
  have h₁ : stdSimplex.δ 1 ≫ F = G := by
    have H₁ : IsReindexing (G ≫ proj C) (𝟙 _) (G ≫ proj C) (fun _ a ↦ a) :=
      fun _ _ _ h ↦ ⟨rfl, h⟩
    refine (comp_reindex H (stdSimplex.δ 1) H₁ ?_ ?_ fun v ↦ ?_).trans
      (reindex_eq_self H₁ rfl rfl fun _ _ ↦ rfl)
    · exact stdSimplex.δ_comp_σ_succ (i := 0)
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm, hG]
      exact congrArg yonedaEquiv.symm (δ_base₂ β γ).2.2
    · obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      ext a
      refine ite_eq_right ?_
      fin_cases l <;> decide
  have h₂ : stdSimplex.δ 2 ≫ F = yonedaEquiv.symm (constantEdge c β).edge := by
    refine hom_ext ?_ fun l t x hs hs' ↦ ?_
    · rw [Category.assoc, reindex_proj, stdSimplex.δ_comp_yonedaEquiv_symm, (δ_base₂ β γ).1,
        yonedaEquiv_symm_comp]
      rw [constantEdge_edge, proj_app_diagonal_app]
    have hσ : stdSimplex.δ 2 ≫ stdSimplex.σ 0 =
        (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun i ↦ ?_
      fin_cases i <;> rfl
    have hG' : stdSimplex.δ 2 ≫ stdSimplex.σ 0 ≫ G =
        const c ≫ diagonalAt C (ComposableArrows.mk₀ (op m)) := by
      rw [← Category.assoc]
      exact app_const G _ _ hσ g.yonedaEquiv_symm_edge_app_zero
    have hd : yonedaEquiv.symm (constantEdge c β).edge =
        lift (const c) (yonedaEquiv.symm (nerve.edgeMk β.op).edge) ≫ diagonal C := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, constantEdge_edge, yonedaEquiv_comp]
      refine congrArg _ (Prod.ext ?_ (yonedaEquiv.apply_symm_apply _).symm)
      exact (yonedaEquiv_const_one c).symm
    have hG'' := app_app_app_eq hG' t
    have hd' := app_eq_diagonal hd t
    obtain ⟨z, hz, hz'⟩ := exists_ev_reindex_eq H ((stdSimplex.δ 2).app l t) x hs
    refine .trans hz' ?_
    refine .trans ((ev_congr hG'' hz).trans (ev_diagonal_app _ _ _)) ?_
    exact ((ev_congr hd' hs').trans (ev_diagonal_app _ _ _)).symm
  have h₀ : yonedaEquiv (stdSimplex.δ 2 ≫ F) = (constantEdge c β).edge := by
    rw [h₂, Equiv.apply_symm_apply]
  have h₁' : yonedaEquiv (stdSimplex.δ 1 ≫ F) = g.edge := by
    rw [h₁, Equiv.apply_symm_apply]
  rw [stdSimplex.yonedaEquiv_δ_comp] at h₀ h₁'
  obtain ⟨x, y, z, e, h, g', t, ht⟩ := Edge.CompStruct.exists_of_simplex (yonedaEquiv F)
  rw [← ht, t.d₂] at h₀
  rw [← ht, t.d₁] at h₁'
  obtain rfl : _ = x := (constantEdge c β).src_eq.symm.trans
    ((congrArg _ h₀.symm).trans e.src_eq)
  obtain rfl : _ = y := (constantEdge c β).tgt_eq.symm.trans
    ((congrArg _ h₀.symm).trans e.tgt_eq)
  obtain rfl : _ = z := g.tgt_eq.symm.trans ((congrArg _ h₁'.symm).trans g'.tgt_eq)
  obtain rfl := Edge.ext h₀
  obtain rfl := Edge.ext h₁'
  have hh : h.edge = F.app _ (yonedaEquiv (stdSimplex.δ 0)) := by
    rw [← t.d₀, ht, ← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
  refine ⟨h, ?_, ⟨t⟩, fun a ha ha' ↦ ?_⟩
  · rw [hh, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, reindex_proj, ← yonedaEquiv_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact (δ_base₂ β γ).2.1
  · have he : G.app _ ((stdSimplex.σ 0).app _ (yonedaEquiv (stdSimplex.δ 0))) = g'.edge := by
      have hδ : stdSimplex.δ 0 ≫ stdSimplex.σ 0 = 𝟙 (Δ[1] : SSet.{u}) :=
        stdSimplex.δ_comp_σ_self (i := 0)
      rw [← yonedaEquiv_comp, hδ, ← yonedaEquiv_comp, Category.id_comp]
      exact yonedaEquiv.apply_symm_apply _
    have hn : num₂ β ((Δ[2] : SSet.{u}).δ 0 (yonedaEquiv (stdSimplex.δ 0))) a = a :=
      ite_eq_right (by decide)
    rw [component_congr hh rfl]
    refine (component_reindex H (yonedaEquiv (stdSimplex.δ 0)) ?_ _ ?_).trans
      (component_congr he hn _)
    · have := isValid_of_edgeAct_ne_zero _ ha
      rw [← δ_naturality_apply, hh, ← δ_naturality_apply, ← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app, reindex_proj] at this
      exact this
    · rw [he, hn]
      exact ha'

end SSet.tuple
