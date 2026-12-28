/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Comma.LeftFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.LeftFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Op

/-!
# Universal arrows in the twisted arrow simplicial set

Let `G : B ⟶ A` be a functor of quasicategories and `a` a vertex of `A`. The restriction of the
twisted arrow simplicial set of `A` along `(a, G) : B ⟶ Aᵒᵖ ⊗ A` classifies the functor
`Hom_A(a, G -)`. We show that an arrow `a ⟶ G b` which is universal, that is, initial in
`B ×_A A_{a/}`, gives an initial vertex of this restriction.

## Main results

* `SSet.twistedArrow.isInitialVertex_of_isPullback`
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet.twistedArrow

open HomotopyCategory

variable {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {G : B ⟶ A} {a : A _⦋0⦌}

omit [A.Quasicategory] [B.Quasicategory] in
/-- The graph of `f` over a constant map at `x` sends a vertex `y` to `(x, f y)`. -/
lemma lift_const_app_zero {X : SSet.{u}} (x : X _⦋0⦌) (f : B ⟶ A) (y : B _⦋0⦌) :
    (lift (const x) f).app _ y = (x, f.app _ y) :=
  Prod.ext (congr($(lift_fst (const x) f).app _ y).trans
    (congrArg Prod.snd (lift_id_const_app_zero x y))) congr($(lift_snd (const x) f).app _ y)

/-- Let `E` be the restriction of the twisted arrow simplicial set of `A` along `(a, G)`. A vertex
of `E` whose arrow `f : a ⟶ G b` is homotopic to a universal arrow is initial. -/
theorem isInitialVertex_of_isPullback {E : SSet.{u}} {g : E ⟶ twistedArrow A} {q : E ⟶ B}
    (sq : IsPullback g q (proj A) (lift (const (opObjEquiv.symm a)) G)) {e : E _⦋0⦌}
    {b : B _⦋0⦌} (hb : q.app _ e = b) {f : Edge a (G.app _ b)} (hf : f.edge = objEquiv (g.app _ e))
    {z : (comma G a) _⦋0⦌} (hz : (comma G a).IsInitialVertex z) (hzb : (comma.π G a).app _ z = b)
    {f' : Edge a (G.app _ b)} (hf' : f'.edge = (comma.leg z).edge) (h : homMk f = homMk f') :
    E.IsInitialVertex e := by
  subst hb
  let c : A ⟶ A.op ⊗ A := lift (const (opObjEquiv.symm a)) (𝟙 A)
  let T : SSet.{u} := pullback (proj A) c
  let gT : T ⟶ twistedArrow A := pullback.fst _ _
  let qT : T ⟶ A := pullback.snd _ _
  have sqT : IsPullback gT qT (proj A) c := .of_hasPullback _ _
  have hc : G ≫ c = lift (const (opObjEquiv.symm a)) G := by
    simp [c, comp_lift, comp_const]
  let k : E ⟶ T := sqT.lift g (q ≫ G) (by rw [Category.assoc, hc, sq.w])
  have hk₁ : k ≫ gT = g := sqT.lift_fst _ _ _
  have hk₂ : k ≫ qT = q ≫ G := sqT.lift_snd _ _ _
  have sq' : IsPullback k q qT G := .of_right (by rw [hk₁, hc]; exact sq) hk₂ sqT
  obtain ⟨i, hi₁, hi₂⟩ := ((Limits.Types.isPullback_iff _ _ _ _).1
    (sqT.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 (idVertex a) a
      ((proj_app_idVertex a).trans (lift_const_app_zero (opObjEquiv.symm a) (𝟙 A) a).symm)
  replace hi₁ : gT.app _ i = idVertex a := hi₁
  replace hi₂ : qT.app _ i = a := hi₂
  have hi : T.IsInitialVertex i := isInitialVertex_of_isPullback_left sqT (by rw [hi₁]; rfl)
  have : LeftFibration qT := .of_isPullback sqT
  obtain ⟨t⟩ := hi.nonempty_edge (k.app _ e)
  have hkq : qT.app _ (k.app _ e) = G.app _ (q.app _ e) := congr($(hk₂).app _ e)
  let f'' : Edge a (G.app _ (q.app _ e)) := (t.map qT).ofEq hi₂ hkq
  obtain ⟨z', hz', hleg⟩ := comma.exists_leg_edge_eq (i := G) (q.app _ e) f''
  refine (comma.isInitialVertex_iff_of_isPullback hi hi₂ sq' t hz' hleg).2
    ((comma.isInitialVertex_iff_of_leg_eq hz' hzb hleg hf'.symm ?_).2 hz)
  rw [← h]
  have ht : (t.map (gT ≫ proj A)).edge = (t.map (qT ≫ c)).edge :=
    congr($(sqT.w).app _ t.edge)
  have hl : (Edge.id a).edge = opObjEquiv ((left A).app _ (t.map gT).edge) := by
    have h₁ : (A.op).σ 0 (opObjEquiv.symm a) = (left A).app _ (t.map gT).edge :=
      (const_app_one (opObjEquiv.symm a) (t.map qT).edge).symm.trans
        ((congr($(lift_fst (const (opObjEquiv.symm a)) (𝟙 A)).app _ (t.map qT).edge)).symm.trans
          (congrArg (fun x : (A.op ⊗ A : SSet) _⦋1⦌ ↦ x.1) ht).symm)
    refine Eq.trans ?_ (congrArg opObjEquiv h₁)
    rw [Edge.id_edge]
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ A.map f.op a) (Subsingleton.elim _ _)
  have hr : f''.edge = (right A).app _ (t.map gT).edge :=
    (congrArg (fun x : (A.op ⊗ A : SSet) _⦋1⦌ ↦ x.2) ht).symm
  have := homMk_eq_of_edge (t.map gT) (f := Edge.id a) (f' := f) (by rw [hi₁]; rfl)
    (by rw [hf, ← hk₁]; rfl) hl hr
  rw [this, homMk_id, Category.id_comp, Category.id_comp]

end SSet.twistedArrow
