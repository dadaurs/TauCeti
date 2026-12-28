/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Edges of the twisted arrow simplicial set

A vertex of the twisted arrow simplicial set of `A` is an edge `f : a ⟶ b` of `A`. An edge from
`f : a ⟶ b` to `f' : a' ⟶ b'` consists of edges `l : a' ⟶ a` and `r : b ⟶ b'` and a `3`-simplex
which exhibits `f'` as the composite `a' ⟶ a ⟶ b ⟶ b'`. We record the resulting identity in the
homotopy category of `A`.

## Main definitions and results

* `SSet.twistedArrow.arrow`: the edge of `A` given by a vertex of `twistedArrow A`.
* `SSet.twistedArrow.idVertex`: the vertex of `twistedArrow A` given by an identity.
* `SSet.twistedArrow.homMk_eq_of_edge`: the identity `f' = l ≫ f ≫ r`.
-/

public section

universe u

open CategoryTheory Simplicial Opposite SimplexCategory

namespace SSet.twistedArrow

open HomotopyCategory

variable {A : SSet.{u}}

/-- Simplices given by equal maps agree. -/
private lemma map_eq {n m k : ℕ} {f : ⦋n⦌ ⟶ ⦋m⦌} {g : ⦋n⦌ ⟶ ⦋k⦌} {h : ⦋k⦌ ⟶ ⦋m⦌} (x : A _⦋m⦌)
    (e : ∀ i, f.toOrderHom i = h.toOrderHom (g.toOrderHom i)) :
    A.map f.op x = A.map g.op (A.map h.op x) := by
  obtain rfl : f = g ≫ h := by ext i : 3; exact e i
  exact map_comp_op _ _ _

/-- The edge of `A` given by a vertex of the twisted arrow simplicial set of `A`. -/
@[expose]
def arrow (x : (twistedArrow A) _⦋0⦌) :
    Edge (opObjEquiv ((left A).app _ x)) ((right A).app _ x) :=
  Edge.mk (objEquiv x)
    ((congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ A.map f.op (objEquiv x))
      (Hom.ext_zero_left (δ 1) (twistInl 0) (by rw [twistInl_apply]; rfl))).trans (left_app x).symm)
    ((congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ A.map f.op (objEquiv x))
      (Hom.ext_zero_left (δ 0) (twistInr 0) (by rw [twistInr_apply]; rfl))).trans
        (right_app x).symm)

lemma arrow_edge (x : (twistedArrow A) _⦋0⦌) : (arrow x).edge = objEquiv x := (rfl)

/-- The composite of two consecutive edges of a simplex. -/
private lemma homMk_comp_homMk_of_simplex {x y z : A _⦋0⦌} {e₀₁ : Edge x y} {e₁₂ : Edge y z}
    {e₀₂ : Edge x z} (s : A _⦋2⦌) (h₂ : A.δ 2 s = e₀₁.edge) (h₀ : A.δ 0 s = e₁₂.edge)
    (h₁ : A.δ 1 s = e₀₂.edge) : homMk e₀₁ ≫ homMk e₁₂ = homMk e₀₂ :=
  homMk_comp_homMk (Edge.CompStruct.mk s h₂ h₀ h₁)

/-- **Edges of the twisted arrow simplicial set.** The target of an edge `t` is the composite of its
source with the two edges of `A` to which `t` projects. -/
private lemma homMk_arrow {x y : (twistedArrow A) _⦋0⦌} (t : Edge x y)
    {l : Edge (opObjEquiv ((left A).app _ y)) (opObjEquiv ((left A).app _ x))}
    (hl : l.edge = opObjEquiv ((left A).app _ t.edge))
    {r : Edge ((right A).app _ x) ((right A).app _ y)} (hr : r.edge = (right A).app _ t.edge) :
    homMk (arrow y) = homMk l ≫ homMk (arrow x) ≫ homMk r := by
  let s : A _⦋3⦌ := objEquiv t.edge
  have hx : objEquiv x = A.map (twistMap (δ (1 : Fin 2))).op s := by
    rw [← t.src_eq]; rfl
  have hy : objEquiv y = A.map (twistMap (δ (0 : Fin 2))).op s := by
    rw [← t.tgt_eq]; rfl
  have hl' : l.edge = A.map (twistInl 1).op s := hl.trans (left_app _)
  have hr' : r.edge = A.map (twistInr 1).op s := hr.trans (right_app _)
  let v : A _⦋2⦌ := A.map (mkOfLeComp (1 : Fin 4) 2 3 (by decide) (by decide)).op s
  let w : A _⦋2⦌ := A.map (mkOfLeComp (0 : Fin 4) 1 3 (by decide) (by decide)).op s
  have h₀ : A.δ 2 v = (arrow x).edge := by
    rw [arrow_edge, hx]
    refine (map_eq _ fun i ↦ ?_).symm
    fin_cases i
    · exact twistMap_twistLeft (δ (1 : Fin 2)) 0
    · exact twistMap_twistRight (δ (1 : Fin 2)) 0
  have h₁ : A.δ 0 v = r.edge := by
    rw [hr']
    refine (map_eq _ fun i ↦ ?_).symm
    fin_cases i <;> exact twistInr_apply _
  have h₂ : A.δ 2 w = l.edge := by
    rw [hl']
    refine (map_eq _ fun i ↦ ?_).symm
    fin_cases i <;> exact twistInl_apply _
  have h₃ : A.δ 1 w = (arrow y).edge := by
    rw [arrow_edge, hy]
    refine (map_eq _ fun i ↦ ?_).symm
    fin_cases i
    · exact twistMap_twistLeft (δ (0 : Fin 2)) 0
    · exact twistMap_twistRight (δ (0 : Fin 2)) 0
  have h₄ : A.δ 0 w = A.δ 1 v := by
    refine (map_comp_op _ _ _).symm.trans (map_eq _ fun i ↦ ?_)
    fin_cases i <;> rfl
  let m : Edge (opObjEquiv ((left A).app _ x)) ((right A).app _ y) := Edge.mk (A.δ 1 v)
    (by rw [← (arrow x).src_eq, ← h₀]; exact (A.δ_comp_δ_apply (i := 1) (j := 1) le_rfl v).symm)
    (by rw [← r.tgt_eq, ← h₁]; exact A.δ_comp_δ_apply (i := 0) (j := 0) le_rfl v)
  rw [homMk_comp_homMk_of_simplex (e₀₂ := m) v h₀ h₁ rfl]
  exact (homMk_comp_homMk_of_simplex (e₁₂ := m) w h₂ h₄ h₃).symm

/-- **Edges of the twisted arrow simplicial set.** Let `t` be an edge of the twisted arrow
simplicial set from `f : a ⟶ b` to `f' : a' ⟶ b'` with projections `l : a' ⟶ a` and `r : b ⟶ b'`.
Then `f' = l ≫ f ≫ r` in the homotopy category. -/
theorem homMk_eq_of_edge {x y : (twistedArrow A) _⦋0⦌} (t : Edge x y) {a b a' b' : A _⦋0⦌}
    {f : Edge a b} (hf : f.edge = objEquiv x) {f' : Edge a' b'} (hf' : f'.edge = objEquiv y)
    {l : Edge a' a} (hl : l.edge = opObjEquiv ((left A).app _ t.edge))
    {r : Edge b b'} (hr : r.edge = (right A).app _ t.edge) :
    homMk f' = homMk l ≫ homMk f ≫ homMk r := by
  obtain rfl : opObjEquiv ((left A).app _ x) = a := by rw [← f.src_eq, hf, ← (arrow x).src_eq]; rfl
  obtain rfl : (right A).app _ x = b := by rw [← f.tgt_eq, hf, ← (arrow x).tgt_eq]; rfl
  obtain rfl : opObjEquiv ((left A).app _ y) = a' := by
    rw [← f'.src_eq, hf', ← (arrow y).src_eq]; rfl
  obtain rfl : (right A).app _ y = b' := by rw [← f'.tgt_eq, hf', ← (arrow y).tgt_eq]; rfl
  obtain rfl : f = arrow x := Edge.ext hf
  obtain rfl : f' = arrow y := Edge.ext hf'
  exact homMk_arrow t hl hr

/-- The vertex of the twisted arrow simplicial set given by the identity of `a`. -/
@[expose]
def idVertex (a : A _⦋0⦌) : (twistedArrow A) _⦋0⦌ :=
  objEquiv.symm (A.σ 0 a)

@[simp]
lemma objEquiv_idVertex (a : A _⦋0⦌) : objEquiv (idVertex a) = A.σ 0 a := (rfl)

/-- The identity of `a` lies over `(a, a)`. -/
lemma proj_app_idVertex (a : A _⦋0⦌) : (proj A).app _ (idVertex a) = (opObjEquiv.symm a, a) := by
  have h (f : ⦋0⦌ ⟶ ⦋1⦌) : A.map f.op (A.σ 0 a) = a := by
    refine (map_comp_op f (SimplexCategory.σ 0) a).symm.trans ?_
    rw [Subsingleton.elim (f ≫ SimplexCategory.σ 0) (𝟙 _), op_id]
    exact Functor.map_id_apply A (op ⦋0⦌) a
  exact Prod.ext (h _) (h _)

end SSet.twistedArrow
