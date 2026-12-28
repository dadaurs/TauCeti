/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Graph
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Factorization
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Cartesian
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Inert

/-!
# Maps of pairs which change one component

A map of tuples over an identity of finite pointed sets is determined by its components
(`SSet.tuple.eq_of_component`). We deduce that a map `x ⟶ (c, c)` of pairs whose second component is
an equivalence is, up to an equivalence, the map `(u, c) ⟶ (c, c)` given by its first component
`u ⟶ c` and the identity of `c` (`SSet.tuple.exists_compStruct_pairEdge`).
-/

public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet.tuple

open finPointedOp graph Labels

variable {C : SSet.{u}}

/-- A map of tuples over an identity of finite pointed sets is determined by its components. -/
theorem eq_of_component {s t : (tuple C) _⦋1⦌} {k : finPointedOp.{u} _⦋0⦌}
    (hs : (proj C).app _ s = finPointedOp.σ 0 k) (ht : (proj C).app _ t = finPointedOp.σ 0 k)
    (h : ∀ a h₁ h₂, component s a h₁ = component t a h₂) : s = t := by
  refine ext (hs.trans ht.symm) fun l θ x hx hx' ↦ ?_
  have hact {i j : Fin 2} (hij : i ≤ j) (a : ℕ) :
      act (n := op ⦋1⦌) (finPointedOp.σ 0 k) hij a = edgeAct (finPointedOp.σ 0 k) a := by
    fin_cases i <;> fin_cases j <;> rfl
  have hv (j : Fin (l.unop.len + 1)) : x j = x (Fin.last _) ∧ x j ≠ 0 ∧
      edgeAct (finPointedOp.σ 0 k) (x j) = x j := by
    have h₁ := hx (Fin.le_last j)
    have h₂ := hx (le_refl (Fin.last _))
    have h₃ := hx (le_refl j)
    rw [NatTrans.naturality_apply, hs] at h₁ h₂ h₃
    have hθ {i j : Fin (l.unop.len + 1)} (hij : i ≤ j) (a : ℕ) :=
      (hact (θ.unop.toOrderHom.monotone hij) a).symm
    exact ⟨((hθ (Fin.le_last j) _).trans h₁.1).symm.trans ((hθ (le_refl _) _).trans h₂.1), h₁.2,
      (hθ (le_refl _) _).trans h₃.1⟩
  let a := x (Fin.last _)
  have hy : x = (fun _ ↦ a : Fin 2 → ℕ) ∘ θ.unop.toOrderHom := funext fun j ↦ (hv j).1
  have hy' : IsSection (n := op ⦋1⦌) (finPointedOp.σ 0 k) fun _ ↦ a := fun i j hij ↦
    ⟨(hact hij a).trans (hv _).2.2, (hv _).2.1⟩
  have key (r : (tuple C) _⦋1⦌) (hr : (proj C).app _ r = finPointedOp.σ 0 k)
      (hx : IsSection ((proj C).app l ((tuple C).map θ r)) x) :
      ∃ h, ev ((tuple C).map θ r) x hx = C.map θ (component r a h) := by
    have hyr : IsSection (n := op ⦋1⦌) ((proj C).app _ r) fun _ ↦ a := hr ▸ hy'
    refine ⟨by rw [hr, (hv _).2.2]; exact (hv _).2.1, ?_⟩
    have h₁ : ev r _ hyr = component r a (by rw [hr, (hv _).2.2]; exact (hv _).2.1) := by
      unfold component value
      congr 1
      exact (hyr.descend_last _).symm
    rw [← h₁]
    revert hx
    rw [hy]
    exact fun hx ↦ ev_map θ r _ hyr hx
  obtain ⟨h₁, e₁⟩ := key s hs hx
  obtain ⟨h₂, e₂⟩ := key t ht hx'
  rw [e₁, e₂, h a h₁ h₂]

/-- The components of a map to a constant tuple end at the given object. -/
lemma δ_zero_component_eq {n : FinPointed.{u}} {c : C _⦋0⦌} {x : (tuple C) _⦋0⦌}
    (f : (tuple C).Edge x ((diagonalAt C (ComposableArrows.mk₀ (op n))).app _ c)) (a : ℕ) (h) :
    C.δ 0 (component f.edge a h) = c := by
  have hd : descend ((proj C).app _ ((tuple C).δ 0 f.edge)) a =
      descend ((proj C).app _ f.edge) a ∘ (SimplexCategory.δ 0).toOrderHom := by
    rw [δ_naturality_apply]
    refine funext fun j ↦ ?_
    fin_cases j
    rfl
  have hne : descend ((proj C).app _ ((tuple C).δ 0 f.edge)) a 0 ≠ 0 := by
    rw [hd]
    exact (isSection_descend _ h (le_refl 1)).2
  refine (value_map f.edge (SimplexCategory.δ 0) hd h hne).trans ?_
  have e : (tuple C).δ 0 f.edge = (diagonal C).app _ (c, ComposableArrows.mk₀ (op n)) :=
    f.tgt_eq.trans (diagonalAt_app_zero _ c)
  refine (value_congr e (a' := a) (by rw [e]) hne).trans ?_
  exact ev_diagonal_app _ _ _

/-- The map `(u, c) ⟶ (c, c)` with the components `e : u ⟶ c` and the identity. -/
abbrev pairEdge {u c : C _⦋0⦌} (e : C.Edge u c) :
    (tuple C).Edge ((toTuple (diagram e)).app _ (nerveEquiv.symm ⟨.mk 2, zeroOne⟩))
      ((toTuple (diagram e)).app _ (nerveEquiv.symm ⟨.mk 2, one⟩)) :=
  edge (diagram e) (homOfLE (m := .mk 2) (le_ones zeroOne))

lemma component_pairEdge {u c : C _⦋0⦌} (e : C.Edge u c) (a : ℕ) (h) :
    component (pairEdge e).edge a h = if a = 1 then e.edge else C.σ 0 c := by
  have h' := h
  rw [Labels.proj_app_edge] at h'
  obtain ⟨ha₀, ha⟩ := FinPointed.act_id_ne_zero_iff.1 h'
  have hv : IsValid ((nerveMap.{u, u} (forget (ULift.{u} (Fin 2)))).app _
      ((nerve _).δ 0 (nerve.edgeMk (homOfLE (m := .mk.{u} 2) (le_ones zeroOne))).edge)) a := by
    rw [(nerve.edgeMk _).tgt_eq]
    exact isValid_mk₀_iff.2 ha
  obtain rfl | rfl : a = 1 ∨ a = 2 := by simp at ha; omega
  · rw [ite_eq_left rfl, ← diagram_app_leEdge e (Fin.zero_le _)]
    exact component_labelled (diagram e) (isLabelling _) _ hv h _
      ((congrArg zeroOne (FinPointed.act_id_of_lt ha)).trans zeroOne_one) rfl
  · rw [ite_eq_right (by decide), ← diagram_app_leEdge_refl e _ (diagram_app_one e)]
    exact component_labelled (diagram e) (isLabelling _) _ hv h _
      ((congrArg zeroOne (FinPointed.act_id_of_lt ha)).trans zeroOne_two) rfl

variable [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- **Maps of pairs which change one component.** -/
theorem exists_compStruct_pairEdge {c : C _⦋0⦌} {x : (tuple C) _⦋0⦌}
    (f : (tuple C).Edge x ((diagonalAt C (ComposableArrows.mk₀ (op (.mk 2)))).app _ c))
    (hf : f.edge ∈ edges E)
    (h₂ : ∀ h, (Edge.mk' (component f.edge 2 h)).IsEquivalence) :
    ∃ (u : C _⦋0⦌) (e : C.Edge u c) (y z : (tuple C) _⦋0⦌) (q : (tuple C).Edge x y)
      (p : (tuple C).Edge y z) (f' : (tuple C).Edge x z), e.edge ∈ E ∧ q.IsEquivalence ∧
        p.edge = (pairEdge e).edge ∧ f'.edge = f.edge ∧ Nonempty (Edge.CompStruct q p f') := by
  have hz : (proj C).app _ ((diagonalAt C (ComposableArrows.mk₀ (op (.mk 2)))).app _ c) =
      nerveEquiv.symm (op (.mk 2)) :=
    (congrArg ((proj C).app _) (diagonalAt_app_zero _ c)).trans
      (proj_app_diagonal_app (n := op ⦋0⦌) _)
  have ha (a) (h : edgeAct ((proj C).app _ f.edge) a ≠ 0) : a = 1 ∨ a = 2 := by
    have h' := isValid_of_edgeAct_ne_zero _ h
    rw [← δ_naturality_apply, f.tgt_eq, hz] at h'
    have h₃ : a < 3 := isValid_mk₀_iff.1 h'
    have h₀ : a ≠ 0 := fun h₀ ↦ h (by rw [h₀, edgeAct_zero])
    omega
  have hf' := (Edge.isEquivalence_mk'_edge_iff (f.map (proj C))).1 hf.1
  have h₁ : edgeAct ((proj C).app _ f.edge) 1 ≠ 0 :=
    edgeAct_ne_zero_of_isEquivalence hf' (by rw [hz]; exact isValid_mk₀_iff.2 (by decide))
      one_ne_zero
  let e : C.Edge (C.δ 1 (component f.edge 1 h₁)) c :=
    .mk (component f.edge 1 h₁) rfl (δ_zero_component_eq f 1 h₁)
  obtain ⟨y, q, p, t, hq, hp, hqc, hpc⟩ := exists_compStruct_of_component f hf'
    (fun a h ↦ if a = 1 then C.σ 0 (component f.edge a h) else C.σ 1 (component f.edge a h))
    (fun a h ↦ by
      dsimp only
      split_ifs
      · exact δ_comp_σ_succ_apply (0 : Fin 2) _
      · exact δ_comp_σ_self_apply (1 : Fin 2) _)
  refine ⟨_, e, y, _, q, p, f, hf.2 1 h₁, ?_, ?_, rfl, t⟩
  · refine (Edge.isEquivalence_mk'_edge_iff _).1 (isEquivalence_of_component (hq ▸ hf.1)
      fun a h ↦ ?_)
    obtain ⟨h', e'⟩ := hqc a h
    rw [e']
    obtain rfl | rfl := ha a h'
    · rw [ite_eq_left rfl]
      have : C.δ 2 (C.σ 0 (component f.edge 1 h')) =
          (Edge.id (C.δ 1 (component f.edge 1 h'))).edge :=
        δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _
      exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) this).2 (Edge.isEquivalence_id _)
    · rw [ite_eq_right (by decide)]
      have : C.δ 2 (C.σ 1 (component f.edge 2 h')) = component f.edge 2 h' :=
        δ_comp_σ_succ_apply (1 : Fin 2) _
      rw [this]
      exact h₂ h'
  · refine eq_of_component hp ?_ fun a h h' ↦ ?_
    · rw [Labels.proj_app_edge, hz]
      exact congrArg Edge.edge (nerve.edgeMk_id _)
    · rw [component_pairEdge]
      obtain ⟨h'', e'⟩ := hpc a h
      rw [e']
      split_ifs with ha₁
      · subst ha₁
        exact δ_comp_σ_self_apply (0 : Fin 2) _
      · refine (δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) _).trans ?_
        rw [δ_zero_component_eq]

end SSet.tuple
