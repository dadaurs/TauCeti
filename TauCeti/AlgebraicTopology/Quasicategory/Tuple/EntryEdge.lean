/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Inert
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.InertProjection

/-!
# The canonical edges from a tuple to its entries are coCartesian

Let `(C, E)` be a geometric setup and let `y` be an object of `Corr(C, E)^⊗`, that is, a finite
tuple of objects of `C`. The canonical edge from `y` to an entry of `y`
(`SSet.corrOperad.entryEdge`) is coCartesian over the finite pointed sets
(`SSet.corrOperad.isCoCartesian_entryEdge`), and it lies over the inert projection at this entry
(`SSet.corrOperad.map_entryEdge`). Hence these edges form a family of coCartesian lifts of the inert
projections (`SSet.corrOperad.inertProjectionLifts`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory TauCeti

namespace SSet.corrOperad

open corr tuple finPointedOp

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} [Quasicategory C] (hE : IsGeometricSetup C E) {a : ℕ}
  {y : (corrOperad C E) _⦋0⦌}

private lemma index_zero_eq (I J : Index.{u} ⦋0⦌) : I = J := by
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _)

/-- An edge between intervals with the same image whose upper endpoints are sent to the last
element, starting at a replaced tuple, is Cartesian over the pointed sets. -/
lemma isCartesian_lastEntry {n m : SimplexCategory} {s : shape.obj n ⟶ tuple C} {θ : m ⟶ n}
    {S : Fin (m.len + 1) → Prop} (hB : IsLocal (base s)) (H : IsLast θ S)
    (ha : IsLastElement (base s) a) (e : (shape.{u}.obj m) _⦋1⦌) (he : S (Index.top (e.obj 0)))
    (he' : (indexMap θ).obj (e.obj 0) = (indexMap θ).obj (e.obj 1)) :
    (Edge.mk' ((lastEntry hB H ha).app _ e)).IsCartesian (tuple.proj C) := by
  have ht : θ.toOrderHom (Index.top (e.obj 1)) = Fin.last n.len :=
    (congrArg Index.top he').symm.trans (H.eq_last he)
  refine isCartesian_proj_of_existsUnique _ (fun b hb hb₀ ↦ ?_)
    fun b hb ↦ isEquivalence_component_lastEntry hB H ha e he' b hb
  obtain ⟨c, hc⟩ := lastEntry_surjective hB H ha e he ht (by rwa [δ_naturality_apply]) hb₀
  let f := (Edge.mk' ((lastEntry hB H ha).app _ e)).map (tuple.proj C)
  have hc' : edgeAct f.edge (edgeAct (Edge.id _).edge c) = b := (edgeAct_edgeAct_id f c).trans hc
  refine ⟨_, ⟨isValid_iff.2 (edgeAct_id_edgeAct (Edge.id _) c), hc'⟩, fun d hd ↦ ?_⟩
  refine lastEntry_injective hB H ha e he ht ?_ ?_ (hd.2.trans hc'.symm) (hd.2.trans_ne hb₀)
  · rw [δ_naturality_apply]
    exact hd.1
  · rw [δ_naturality_apply]
    exact isValid_iff.2 (edgeAct_id_edgeAct (Edge.id _) c)

/-- The canonical edge from a tuple to one of its entries is coCartesian over the finite pointed
sets. -/
theorem isCoCartesian_entryEdge (ha : IsEntryAt y a) :
    (entryEdge hE ha).IsCoCartesian (proj C E) := by
  have hB := isLocal_base y
  have H := isLast_isLastVertex (collapse_last ⦋0⦌)
  have h₁ : fstLeg (entryEdge hE ha).edge = (lastEntry hB H ha).app _ (yonedaEquiv left) :=
    yonedaEquiv_comp _ _
  have h₂ : sndLeg (entryEdge hE ha).edge = (lastEntry hB H ha).app _ (yonedaEquiv right) :=
    yonedaEquiv_comp _ _
  refine isCoCartesian_toNerve (tuple.proj C) (tuple.isGeometricSetup_edges hE) (fun _ he ↦ he.1)
    _ ?_ ?_
  · rw [h₁]
    exact isCartesian_lastEntry hB H ha (yonedaEquiv left) rfl (index_zero_eq _ _)
  · rw [h₂]
    exact isEquivalence_of_component (isEquivalence_proj_lastEntry hB H ha _ rfl) fun b hb ↦
      isEquivalence_component_lastEntry hB H ha (yonedaEquiv right) (index_zero_eq _ _) b hb

private lemma eq_mk₁_op (F : ComposableArrows FinPointed.{u}ᵒᵖ 1) {k l : FinPointed.{u}}
    (f : k ⟶ l) (h₀ : F.obj 0 = op l) (h₁ : F.obj 1 = op k)
    (h : ∀ b < k.len + 1, edgeAct F b = f.act b) : F = ComposableArrows.mk₁ f.op := by
  obtain ⟨X, Y, g, rfl⟩ := ComposableArrows.mk₁_surjective F
  obtain rfl : X = op l := h₀
  obtain rfl : Y = op k := h₁
  exact congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (FinPointed.hom_ext_act h))

variable {n : FinPointed.{u}} (hy : (proj C E).app _ y = n.vertex)

omit [Quasicategory C] in
include hy in
lemma base_obj_of_app_eq (I : Index.{u} ⦋0⦌) : (base y.val).obj I = op n := by
  rw [index_zero_eq I (interval 0 0 le_rfl)]
  exact congrArg (fun F : ComposableArrows FinPointed.{u} 0 ↦ op (F.obj 0)) hy

omit [Quasicategory C] in
include hy in
lemma act_base_map {I J : Index.{u} ⦋0⦌} (f : I ⟶ J) {b : ℕ} (hb : b < n.len + 1) :
    ((base y.val).map f).unop.act b = b := by
  obtain rfl := index_zero_eq I J
  rw [Subsingleton.elim f (𝟙 I), (base y.val).map_id]
  refine FinPointed.act_id_of_lt (hb.trans_eq ?_)
  rw [base_obj_of_app_eq hy]

omit [Quasicategory C] in
include hy in
lemma isEntryAt_of_app_eq (i : Fin n.len) : IsEntryAt y (i + 1) where
  lt := by
    rw [base_obj_of_app_eq hy]
    exact Nat.succ_lt_succ i.isLt
  ne_zero := Nat.succ_ne_zero _

private lemma act_ρ (i : Fin n.len) {b : ℕ} (hb : b < n.len + 1) :
    (FinPointed.ρ i).act b = if b = i + 1 then 1 else 0 := by
  rw [FinPointed.Hom.act_of_lt _ hb, FinPointed.ρ_toFun]
  by_cases h : b = i + 1
  · subst h
    simp [Fin.ext_iff]
  · simp [Fin.ext_iff, h]

include hy in
/-- The canonical edge from a tuple to its entry at `i` lies over the inert projection `ρ i`. -/
theorem map_entryEdge (i : Fin n.len) (ha : IsEntryAt y (i + 1)) :
    ((entryEdge hE ha).map (proj C E)).edge = (nerve.edgeMk (FinPointed.ρ i)).edge := by
  have hB := isLocal_base y
  have H := isLast_isLastVertex (collapse_last ⦋0⦌)
  have h₁ : fstLeg (entryEdge hE ha).edge = (lastEntry hB H ha).app _ (yonedaEquiv left) :=
    yonedaEquiv_comp _ _
  have h₂ : sndLeg (entryEdge hE ha).edge = (lastEntry hB H ha).app _ (yonedaEquiv right) :=
    yonedaEquiv_comp _ _
  refine toNerve_app_eq_mk₁ (tuple.proj C) (F := tuple.edges E) (fun _ he ↦ he.1)
    (entryEdge hE ha).edge (FinPointed.ρ i) ?_ ?_
  · rw [h₁]
    have hn : ¬ isLastVertex (joinVertex.obj ⦋0⦌)
        (Index.top ((yonedaEquiv left.{u}).obj 1)) := by decide
    have hc := (IsEntry.card_of_notMem (B := indexMap (collapse ⦋0⦌) ⋙ base y.val)
      (U := fun v ↦ isLastVertex _ (Index.top v)) (v := (yonedaEquiv left).obj 1) hn).trans
      (congrArg (fun k : FinPointed.{u}ᵒᵖ ↦ k.unop.len) (base_obj_of_app_eq hy _))
    refine eq_mk₁_op _ _ ?_ ?_ fun b hb ↦ ?_
    · rw [lastEntry_proj_app]
      exact congrArg op (FinPointed.ext (IsEntry.card_of_mem
        (U := fun v ↦ isLastVertex _ (Index.top v)) (v := (yonedaEquiv left).obj 0) rfl))
    · rw [lastEntry_proj_app]
      exact congrArg op (FinPointed.ext hc)
    · refine (edgeAct_lastEntry hB H ha _ (hb.trans_eq (congrArg (· + 1) hc.symm))).trans ?_
      have hl := act_base_map hy (corr.toTop ((indexMap (collapse ⦋0⦌)).obj
        ((yonedaEquiv left).obj 0))) (b := i + 1) (Nat.succ_lt_succ i.isLt)
      rw [act_ρ i hb]
      split_ifs with hbi
      · subst hbi
        exact IsEntry.fn_of_mem_of_notMem (U := fun v ↦ isLastVertex _ (Index.top v)) _ hn rfl
          ((act_base_map hy _ hb).trans hl.symm)
      · refine IsEntry.fn_eq_zero (U := fun v ↦ isLastVertex _ (Index.top v)) _ hn rfl
          fun h ↦ hbi ?_
        exact (act_base_map hy _ hb).symm.trans (h.trans hl)
  · rw [h₂]
    have hc (j : Fin 2) := IsEntry.card_of_mem (B := indexMap (collapse ⦋0⦌) ⋙ base y.val)
      (U := fun v ↦ isLastVertex _ (Index.top v)) (v := (yonedaEquiv right).obj j) rfl
    refine eq_mk₁_op _ (𝟙 (.mk 1)) ?_ ?_ fun b hb ↦ ?_
    · rw [lastEntry_proj_app]
      exact congrArg op (FinPointed.ext (hc 0))
    · rw [lastEntry_proj_app]
      exact congrArg op (FinPointed.ext (hc 1))
    · refine (edgeAct_lastEntry hB H ha _ (hb.trans_eq (congrArg (· + 1) (hc 1).symm))).trans ?_
      exact (IsEntry.fn_of_mem (U := fun v ↦ isLastVertex _ (Index.top v)) _ rfl b).trans
        (FinPointed.act_id_of_lt hb).symm

/-- The canonical edges from a tuple to its entries are coCartesian lifts of the inert
projections. -/
noncomputable def inertProjectionLifts : InertProjectionLifts (proj C E) n y where
  app_eq := hy
  color i := entryObj hE (isEntryAt_of_app_eq hy i)
  edge i := entryEdge hE (isEntryAt_of_app_eq hy i)
  isCoCartesian _ := isCoCartesian_entryEdge hE _
  map_edge i := map_entryEdge hE hy i _

end SSet.corrOperad
