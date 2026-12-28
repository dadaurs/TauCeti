/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Diagonal
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Factorization
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.EntryEdge

/-!
# Tuples of length one

The inclusion `SSet.tuple.single C` identifies `C` with the fibre of `tuple C` over the pointed set
`⟨1⟩`: a diagram of tuples over the constant diagram at `⟨1⟩` comes from a diagram in `C`
(`SSet.tuple.exists_comp_single_eq`).

Consequently, every map of tuples which lies over an isomorphism and has its components in a
geometric setup `E` is obtained from the edges of `C` in `E` by base change and composition, up to
equivalence (`SSet.tuple.edges_induction_single`). This reduces statements about all maps of tuples
to statements about edges of `C`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TauCeti

namespace SSet.tuple

open finPointedOp

variable {C K : SSet.{u}}

/-- The pointed set `⟨1⟩`, as a vertex of the nerve of `Fin_*ᵒᵖ`. -/
private abbrev pt₁ : finPointedOp.{u} _⦋0⦌ := ComposableArrows.mk₀ (op (FinPointed.mk 1))

private lemma isValid_iff_lt {k : finPointedOp.{u} _⦋0⦌} {a : ℕ} :
    IsValid k a ↔ a < (k.obj 0).unop.len + 1 := by
  have h : k = ComposableArrows.mk₀ (k.obj 0) := ComposableArrows.ext₀ rfl
  exact (Iff.of_eq (congrArg (IsValid · a) h)).trans (isValid_mk₀_iff (X := k.obj 0))

/-- A pointed set with exactly one element `a` other than the basepoint is `⟨1⟩`. -/
private lemma obj_zero_eq {k : finPointedOp.{u} _⦋0⦌} {a : ℕ} (ha : IsValid k a) (ha₀ : a ≠ 0)
    (h : ∀ b, IsValid k b → b ≠ 0 → b = a) : a = 1 ∧ k.obj 0 = op (FinPointed.mk 1) := by
  simp only [isValid_iff_lt] at ha h
  have h₁ := h 1 (by omega) one_ne_zero
  refine ⟨h₁.symm, Opposite.unop_injective (FinPointed.ext ?_)⟩
  change (k.obj 0).unop.len = 1
  by_contra h₂
  have := h 2 (by omega) two_ne_zero
  omega

private lemma edgeAct_const_app (e : K _⦋1⦌) {a : ℕ} (ha : a < 2) :
    edgeAct ((const pt₁ : K ⟶ finPointedOp.{u}).app _ e) a = a := by
  rw [const_app_one]
  exact (isValid_mk₀_iff (X := op (FinPointed.mk 1))).2 ha

/-- **The tuples of length one.** A diagram of tuples over the constant diagram at `⟨1⟩` comes from
a diagram in `C`. -/
theorem exists_comp_single_eq (g : K ⟶ tuple C)
    (hg : g ≫ proj C = const (ComposableArrows.mk₀ (op (FinPointed.mk 1)))) :
    ∃ g' : K ⟶ C, g' ≫ single C = g := by
  refine ⟨elements.lift (𝟙 K) (fun _ ↦ 1) (fun e ↦ ⟨edgeAct_const_app e one_lt_two, one_ne_zero⟩) ≫
    evalOver g hg, hom_ext ?_ fun n s x hs hs' ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg _ (diagonalAt_proj _)).trans
      ((comp_const _ _).trans hg.symm))
  · have hx : x = fun _ ↦ 1 := funext fun j ↦ by
      have h := hs' (le_refl j)
      have h' : x j < ((show Fin (n.unop.len + 1) ⥤ FinPointed.{u}ᵒᵖ from
          (proj C).app n (g.app n s)).obj j).unop.len + 1 := h.1 ▸ FinPointed.Hom.act_lt _ _
      have e : (proj C).app n (g.app n s) = (const pt₁).app n s :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hg n) s
      rw [e] at h'
      have h'' : x j < 2 := h'
      have := h.2
      omega
    subst hx
    exact ev_diagonal_app _ _ _

/-- A map of tuples over an identity of `⟨1⟩` comes from an edge of `C`. -/
lemma exists_single_app_eq {t : (tuple C) _⦋1⦌} (ht : (proj C).app _ t =
      finPointedOp.σ 0 (ComposableArrows.mk₀ (op (FinPointed.mk 1)))) :
    ∃ e, (single C).app _ e = t := by
  obtain ⟨g, hg⟩ := exists_comp_single_eq (yonedaEquiv.symm t) (yonedaEquiv.injective (by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ht.trans (σ_zero_eq_yonedaEquiv_const _)))
  exact ⟨yonedaEquiv g, by rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]⟩

/-- **Induction on maps of tuples.** A property of the maps of tuples with components in a geometric
setup holds for all of them if it holds for the equivalences and for the edges of `C`, considered as
maps between tuples of length one, and if it is stable under composition and base change. -/
theorem edges_induction_single [Quasicategory C] {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E)
    {P : (tuple C) _⦋1⦌ → Prop}
    (equivalence : ∀ {x y : (tuple C) _⦋0⦌} (e : (tuple C).Edge x y), e.IsEquivalence → P e.edge)
    (comp : ∀ {x y z : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y} {g : (tuple C).Edge y z}
      {h : (tuple C).Edge x z}, Edge.CompStruct f g h → f.edge ∈ edges E → g.edge ∈ edges E →
        P f.edge → P g.edge → P h.edge)
    (pullback : ∀ {s : Δ[1] ⊗ Δ[1] ⟶ tuple C}, IsPullbackSquare s →
      (square.edgeFst s 1).edge ∈ edges E → P (square.edgeFst s 1).edge →
        P (square.edgeFst s 0).edge)
    (single : ∀ e ∈ E, P ((single C).app _ e)) {f : (tuple C) _⦋1⦌} (hf : f ∈ edges E) : P f := by
  refine edges_induction hE equivalence comp pullback (fun {x z} f hf hz ↦ ?_) hf
  by_cases h₁ : ∃ a, IsValid ((proj C).app _ z) a ∧ a ≠ 0
  · have hp : (proj C).app _ f.edge = finPointedOp.σ 0 pt₁ := by
      obtain ⟨a, ha, ha₀⟩ := h₁
      have hp₀ := (Edge.isEquivalence_mk'_edge_iff (f.map (proj C))).1 hf.1
      have e₀ := (f.map (proj C)).src_eq
      have e₁ := (f.map (proj C)).tgt_eq
      obtain ⟨rfl, h₁⟩ := obj_zero_eq ha ha₀ fun b hb hb₀ ↦ (hz b hb hb₀).trans (hz a ha ha₀).symm
      have hc₀ : edgeAct ((proj C).app _ f.edge) 1 ≠ 0 :=
        edgeAct_ne_zero_of_isEquivalence hp₀ ha one_ne_zero
      have hc : IsValid ((proj C).app _ x) (edgeAct ((proj C).app _ f.edge) 1) := by
        rw [← e₀]
        exact isValid_edgeAct _ _
      obtain ⟨hc₁, h₀⟩ := obj_zero_eq hc hc₀ fun b hb hb₀ ↦ by
        obtain ⟨a, ha, rfl⟩ := exists_isValid_edgeAct_eq hf.1 (a := b) (by
          rw [← e₀] at hb
          exact hb)
        rw [hz a ?_ fun h ↦ hb₀ (by rw [h, edgeAct_zero])]
        exact e₁ ▸ ha
      rw [← e₀] at h₀
      rw [← e₁] at h₁
      refine (corrOperad.eq_mk₁_op _ (𝟙 (FinPointed.mk 1)) h₀ h₁ fun b hb ↦ ?_).trans
        (corrOperad.eq_mk₁_op _ (𝟙 (FinPointed.mk 1)) rfl rfl fun b _ ↦ rfl).symm
      rw [FinPointed.act_id_of_lt hb]
      obtain rfl | rfl : b = 0 ∨ b = 1 := by
        have : b < 2 := hb
        omega
      · exact edgeAct_zero _
      · exact hc₁
    obtain ⟨e, he⟩ := exists_single_app_eq hp
    refine he ▸ single e ?_
    have h : edgeAct ((proj C).app _ f.edge) 1 ≠ 0 := by
      rw [hp, show edgeAct (finPointedOp.σ 0 pt₁) 1 = 1 from 
        (isValid_mk₀_iff (X := op (FinPointed.mk 1))).2 one_lt_two]
      exact one_ne_zero
    have := hf.2 1 h
    rw [component_congr he.symm rfl h] at this
    exact Set.mem_of_eq_of_mem (component_diagonalAt_app _ e 1 _).symm this
  · refine equivalence f ((Edge.isEquivalence_mk'_edge_iff f).1
      (isEquivalence_of_component hf.1 fun a ha ↦ (h₁ ⟨a, ?_, ?_⟩).elim))
    · have := isValid_of_edgeAct_ne_zero _ ha
      rwa [← δ_naturality_apply, f.tgt_eq] at this
    · rintro rfl
      exact ha (edgeAct_zero _)

end SSet.tuple
