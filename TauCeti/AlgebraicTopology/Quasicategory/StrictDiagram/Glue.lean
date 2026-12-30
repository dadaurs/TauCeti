/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearOver
public import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Simplices of function complexes, glued from the simplices of the source

A simplicial set `A` is the colimit of its simplices, so that a simplex of `Fun(A, X)` amounts to
a compatible family of simplices of `Fun(Δ[k], X)`, indexed by the simplices of `A`. If `X` is a
quasicategory, the same holds for the cores `Fun(A, X)^≃`, since equivalences of functors are
detected on the vertices of `A`.

## Main definitions

* `SSet.ihomGlue`: the simplex of `Fun(A, X)` given by a compatible family.

## Main results

* `SSet.pre_ihomGlue`: its restriction to the simplices of `A`.
* `SSet.ihom_ext_of_pre`: a simplex of `Fun(A, X)` is determined by these restrictions.
* `SSet.mem_core_of_pre_mem_core`: detection of the core.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

universe u

namespace SSet

/-- The identity of `⦋k⦌` as a simplex of `Δ[k]`. -/
@[expose]
def stdSimplex.top (k : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.{u}.obj k.unop).obj k :=
  stdSimplex.objEquiv.symm (𝟙 k.unop)

variable {A X : SSet.{u}} {m : SimplexCategoryᵒᵖ}

/-- The map classified by a simplex, for a simplex of any object of the simplex category. -/
abbrev ofSimplex {k : SimplexCategoryᵒᵖ} (x : A.obj k) : SSet.stdSimplex.obj k.unop ⟶ A :=
  yonedaEquiv.symm x

lemma ofSimplex_app {k c : SimplexCategoryᵒᵖ} (x : A.obj k)
    (y : (SSet.stdSimplex.{u}.obj k.unop).obj c) :
    (ofSimplex x).app c y = A.map (stdSimplex.objEquiv y).op x := by
  rfl

/-- The simplex of `Fun(A, X)` given by a compatible family of simplices of `Fun(Δ[k], X)` for the
simplices of `A`. -/
@[expose]
def ihomGlue (w : ∀ k (_ : A.obj k), ((ihom (SSet.stdSimplex.obj k.unop)).obj X).obj m)
    (hw : ∀ {k k'} (θ : k ⟶ k') (x : A.obj k),
      w k' (A.map θ x) = ((pre (SSet.stdSimplex.map θ.unop)).app X).app m (w k x)) :
    ((ihom A).obj X).obj m :=
  show Functor.HomObj _ _ _ from
  { app k r := ↾fun x ↦ (show Functor.HomObj _ _ _ from w k x).app k r (stdSimplex.top k)
    naturality {k k'} θ r := by
      ext x
      let w' := show Functor.HomObj _ _ _ from w k x
      have h : (show Functor.HomObj _ _ _ from w k' (A.map θ x)).app k' (r ≫ θ)
            (stdSimplex.top k') =
          w'.app k' (r ≫ θ) ((SSet.stdSimplex.map θ.unop).app k' (stdSimplex.top k')) :=
        (congrArg (fun z : ((ihom (SSet.stdSimplex.obj k'.unop)).obj X).obj m ↦
          Functor.HomObj.app z k' (r ≫ θ) (stdSimplex.top k')) (hw θ x)).trans
            (pre_app_app_app (SSet.stdSimplex.map θ.unop) (w k x) (r ≫ θ) (stdSimplex.top k'))
      refine h.trans (.trans (congrArg (w'.app k' (r ≫ θ)) ?_)
        (ConcreteCategory.congr_hom (w'.naturality θ r) (stdSimplex.top k)))
      exact stdSimplex.objEquiv.injective ((Category.id_comp θ.unop).trans
        (Category.comp_id θ.unop).symm) }

lemma pre_ihomGlue (w : ∀ k (_ : A.obj k), ((ihom (SSet.stdSimplex.obj k.unop)).obj X).obj m)
    (hw : ∀ {k k'} (θ : k ⟶ k') (x : A.obj k),
      w k' (A.map θ x) = ((pre (SSet.stdSimplex.map θ.unop)).app X).app m (w k x))
    {k : SimplexCategoryᵒᵖ} (x : A.obj k) :
    ((pre (ofSimplex x)).app X).app m (ihomGlue w hw) = w k x := by
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext y
  refine (pre_app_app_app _ _ _ _).trans ?_
  let f : k ⟶ c := (stdSimplex.objEquiv y).op
  refine (congrArg (fun z : ((ihom (SSet.stdSimplex.obj c.unop)).obj X).obj m ↦
    Functor.HomObj.app z c a (stdSimplex.top c)) (hw f x)).trans ?_
  refine (pre_app_app_app (SSet.stdSimplex.map f.unop) (w k x) a (stdSimplex.top c)).trans ?_
  refine congrArg (Functor.HomObj.app (w k x) c a) ?_
  exact stdSimplex.objEquiv.injective (Category.id_comp f.unop)

/-- A simplex of `Fun(A, X)` is determined by its restrictions to the simplices of `A`. -/
lemma ihom_ext_of_pre {z z' : ((ihom A).obj X).obj m}
    (h : ∀ k (x : A.obj k), ((pre (ofSimplex x)).app X).app m z =
      ((pre (ofSimplex x)).app X).app m z') : z = z' := by
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext x
  have hx : (ofSimplex x).app c (stdSimplex.top c) = x := A.map_id_apply c x
  have h' := congrArg (fun z : ((ihom (SSet.stdSimplex.obj c.unop)).obj X).obj m ↦
    Functor.HomObj.app z c a (stdSimplex.top c)) (h c x)
  have h₁ := pre_app_app_app (ofSimplex x) z a (stdSimplex.top c)
  have h₂ := pre_app_app_app (ofSimplex x) z' a (stdSimplex.top c)
  rw [hx] at h₁ h₂
  exact h₁.symm.trans (h'.trans h₂)

/-- If the restriction of a simplex along `κ` lies in the core, then so do its edges. -/
lemma isEquivalence_map_pre_of_mem_core [Quasicategory X] {L : SSet.{u}} (κ : L ⟶ A)
    {z : ((ihom A).obj X).obj m}
    (h : ((pre κ).app X).app m z ∈ ((ihom L).obj X).core.obj m) (f : ⦋1⦌ ⟶ m.unop) :
    ((Edge.mk' (((ihom A).obj X).map f.op z)).map ((pre κ).app X)).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq
    (NatTrans.naturality_apply ((pre κ).app X) f.op z)).2 ((mem_core_iff _).1 h f)

/-- A simplex of `Fun(A, X)` lies in the core if its restrictions to the simplices of `A` do. -/
theorem mem_core_of_pre_mem_core [Quasicategory X] {z : ((ihom A).obj X).obj m}
    (h : ∀ k (x : A.obj k), ((pre (ofSimplex x)).app X).app m z ∈
      ((ihom (SSet.stdSimplex.obj k.unop)).obj X).core.obj m) :
    z ∈ ((ihom A).obj X).core.obj m :=
  (mem_core_iff (X := (ihom A).obj X) z).2 fun f ↦
    Edge.isEquivalence_of_forall_exists_map_pre _ fun x ↦
      ⟨_, ofSimplex x, stdSimplex.top _, A.map_id_apply _ x,
        isEquivalence_map_pre_of_mem_core _ (h _ x) f⟩

end SSet
