/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Vertex
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Sections of a family of finite pointed sets

A map to the elements of a family `b : K ⟶ N(Fin_*ᵒᵖ)` lying over a map `h : P ⟶ K` is determined
by the elements which it chooses at the vertices of `P` (`SSet.elements.hom_ext`), and a choice of
elements at the vertices comes from such a map as soon as it is compatible with the edges of `P`
(`SSet.elements.lift`).
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

/-- The map of pointed sets given by an edge of `finPointedOp`, acting on natural numbers. -/
def finPointedOp.edgeAct (e : finPointedOp.{u} _⦋1⦌) (a : ℕ) : ℕ :=
  finPointedOp.act (n := op ⦋1⦌) e (Fin.zero_le 1) a

@[simp]
lemma finPointedOp.edgeAct_zero (e : finPointedOp.{u} _⦋1⦌) : edgeAct e 0 = 0 :=
  finPointedOp.act_zero _ _

lemma finPointedOp.act_eq_edgeAct {n : SimplexCategoryᵒᵖ} (t : finPointedOp.{u}.obj n)
    {i j : Fin (n.unop.len + 1)} (h : i ≤ j) (a : ℕ) :
    act t h a =
      edgeAct (finPointedOp.map (SimplexCategory.mkOfLe (n := n.unop.len) i j h).op t) a :=
  rfl

lemma finPointedOp.edgeAct_δ (t : finPointedOp.{u} _⦋2⦌) (a : ℕ) :
    edgeAct (finPointedOp.δ 2 t) (edgeAct (finPointedOp.δ 0 t) a) =
      edgeAct (finPointedOp.δ 1 t) a :=
  act_act (n := op ⦋2⦌) t (i := 0) (j := 1) (k := 2) (by decide) (by decide) a

lemma finPointedOp.edgeAct_edgeAct {x y z : finPointedOp.{u} _⦋0⦌} {f : finPointedOp.Edge x y}
    {g : finPointedOp.Edge y z} {h : finPointedOp.Edge x z} (s : Edge.CompStruct f g h) (a : ℕ) :
    edgeAct f.edge (edgeAct g.edge a) = edgeAct h.edge a := by
  rw [← s.d₂, ← s.d₀, ← s.d₁, edgeAct_δ]

variable {K P : SSet.{u}} {b : K ⟶ finPointedOp.{u}}

namespace elements

/-- The element chosen at a vertex of `elements b`. -/
def num (v : (elements b) _⦋0⦌) : ℕ := v.val.snd 0

lemma snd_eq_num {n : SimplexCategoryᵒᵖ} (s : (elements b).obj n) (i : Fin (n.unop.len + 1)) :
    s.val.snd i = num ((elements b).map (SimplexCategory.const ⦋0⦌ n.unop i).op s) :=
  rfl

lemma num_edge (e : (elements b) _⦋1⦌) :
    finPointedOp.edgeAct (b.app _ e.val.fst) (num ((elements b).δ 0 e)) =
      num ((elements b).δ 1 e) ∧ num ((elements b).δ 1 e) ≠ 0 :=
  e.property (Fin.zero_le 1)

/-- Maps to the elements of a family are determined by the underlying maps and by the elements
chosen at the vertices. -/
lemma hom_ext {f g : P ⟶ elements b} (h : f ≫ π b = g ≫ π b)
    (h' : ∀ v : P _⦋0⦌, num (f.app _ v) = num (g.app _ v)) : f = g := by
  ext n s
  have hπ : (f.app n s).val.fst = (g.app n s).val.fst :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h n) s :)
  refine Subtype.ext (Prod.ext hπ (funext fun i ↦ ?_))
  have H (k : P ⟶ elements b) : (k.app n s).val.snd i =
      num (k.app _ (P.map (SimplexCategory.const ⦋0⦌ n.unop i).op s)) :=
    (snd_eq_num _ _).trans (congrArg num (ConcreteCategory.congr_hom (k.naturality _) s).symm)
  exact (H f).trans ((h' _).trans (H g).symm)

variable (h : P ⟶ K) (y : P _⦋0⦌ → ℕ)
  (hy : ∀ e : P _⦋1⦌, finPointedOp.edgeAct ((h ≫ b).app _ e) (y (P.δ 0 e)) = y (P.δ 1 e) ∧
    y (P.δ 1 e) ≠ 0)

include hy in
lemma isSection_vertices {n : SimplexCategoryᵒᵖ} (s : P.obj n) :
    IsSection (b.app n (h.app n s))
      (fun i ↦ y (P.map (SimplexCategory.const ⦋0⦌ n.unop i).op s)) := by
  intro i j hij
  let θ := SimplexCategory.mkOfLe (n := n.unop.len) i j hij
  have H := hy (P.map θ.op s)
  have e₀ : P.δ 0 (P.map θ.op s) = P.map (SimplexCategory.const ⦋0⦌ n.unop j).op s := by
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    congr 3
    ext a
    fin_cases a
    rfl
  have e₁ : P.δ 1 (P.map θ.op s) = P.map (SimplexCategory.const ⦋0⦌ n.unop i).op s := by
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    congr 3
    ext a
    fin_cases a
    rfl
  rw [e₀, e₁] at H
  have e : (h ≫ b).app _ (P.map θ.op s) = finPointedOp.map θ.op (b.app n (h.app n s)) :=
    ConcreteCategory.congr_hom ((h ≫ b).naturality θ.op) s
  rwa [e] at H

/-- The map to the elements of a family given by a choice of elements at the vertices which is
compatible with the edges. -/
def lift : P ⟶ elements b where
  app n := ↾fun s ↦ ⟨(h.app n s, fun i ↦ y (P.map (SimplexCategory.const ⦋0⦌ n.unop i).op s)),
    isSection_vertices h y hy s⟩
  naturality n m θ := by
    ext s
    have hθ := ConcreteCategory.congr_hom (h.naturality θ) s
    refine Subtype.ext (Prod.ext hθ ?_)
    exact funext fun i ↦ congrArg y (map_const_map θ s i)

@[reassoc (attr := simp)]
lemma lift_π : lift h y hy ≫ π b = h := rfl

@[simp]
lemma num_lift_app (v : P _⦋0⦌) : num ((lift h y hy).app _ v) = y v := by
  refine congrArg y ?_
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ _) (𝟙 _), op_id]
  simp

end elements

end SSet
