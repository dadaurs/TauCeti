/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Lifts
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Strict models of coCartesian fibrations over the nerve of a category

Let `q : E ⟶ N(C)` be a coCartesian fibration over the nerve of a small category. We construct a
functor `SSet.strictModel q` from `C` to simplicial sets. Its value at `c` is the quasicategory of
coCartesian lifts of `N(C_{c/}) ⟶ N(C)`. Evaluation at the identity of `c` is a trivial fibration to
the fibre of `q` over `c`, and the functors given by the morphisms of `C` correspond to coCartesian
transport of the fibres.

## Main definitions

* `SSet.strictModel q`: the functor.
* `SSet.strictModel.eval q c`: the comparison with the fibre over `c`.

## Main results

* `SSet.strictModel.rlp_eval`: the comparison is a trivial fibration.
* `SSet.strictModel.exists_isEquivalence_map_eval`: compatibility with transport.

## References

* J. Lurie, *Higher Topos Theory*, §3.3.2 and Proposition 3.2.5.18.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  MorphismProperty

/-- The contraction of the nerve given by an initial object is constant at this object. -/
lemma _root_.CategoryTheory.Limits.IsInitial.lift_const_nerveContraction_h {C : Type u}
    [Category.{u} C]
    {x : C} (hx : IsInitial x) :
    lift (SSet.const (X := Δ[1]) (Y := nerve C) (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫
      (IsInitial.nerveContraction hx).h = SSet.const (nerveEquiv.symm x) := by
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  have hobj (F : (nerve C) _⦋n⦌) (hF : ∀ k, F.obj k = x) :
      F = (SSet.const (X := Δ[1]) (Y := nerve C) (nerveEquiv.symm x)).app _ p :=
    CategoryTheory.Functor.ext hF fun i j f ↦ (hx.ofIso (eqToIso (hF i).symm)).hom_ext _ _
  refine hobj _ fun k ↦ ?_
  refine (IsInitial.nerveContraction_h_app_obj hx _ k).trans ?_
  split_ifs <;> rfl

namespace SSet

variable {C : Type u} [SmallCategory C]

section

variable {E B : SSet.{u}} (q : E ⟶ B) (φ : nerve C ⟶ B)

/-- The strict model of the pullback of a coCartesian fibration along a map `φ` from the nerve of a
category. -/
@[expose]
def strictModelAlong : C ⥤ SSet.{u} where
  obj c := coCartesianLifts q (nerveMap (Under.forget c) ≫ φ)
  map f := coCartesianLifts.restrict q (nerveMap (Under.map f)) rfl
  map_id c := coCartesianLifts.restrict_eq_id _ _
    ((congrArg nerveMap (Under.mapId_eq c)).trans (TauCeti.nerveMap_id _))
  map_comp {c c' c''} f g := by
    have h := coCartesianLifts.restrict_comp_restrict (q := q)
      (φ := nerveMap (Under.forget c) ≫ φ) (φ' := nerveMap (Under.forget c') ≫ φ)
      (φ'' := nerveMap (Under.forget c'') ≫ φ) (nerveMap (Under.map f)) rfl
      (nerveMap (Under.map g)) rfl
    exact (coCartesianLifts.restrict_congr (congrArg nerveMap (Under.mapComp_eq f g)) _ _).trans
      h.symm

namespace strictModelAlong

lemma obj_eq (c : C) :
    (strictModelAlong q φ).obj c = coCartesianLifts q (nerveMap (Under.forget c) ≫ φ) :=
  (rfl)

instance [InnerFibration q] (c : C) : Quasicategory ((strictModelAlong q φ).obj c) :=
  inferInstanceAs (Quasicategory (coCartesianLifts q _ : SSet))

/-- Evaluation at the identity of `c`. -/
@[expose]
def eval (c : C) : (strictModelAlong q φ).obj c ⟶ fiber q (φ.app _ (nerveEquiv.symm c)) :=
  coCartesianLifts.eval q (T := nerve (Under c)) (nerveEquiv.symm (Under.mk (𝟙 c))) rfl

theorem rlp_eval [Quasicategory B] [CoCartesianFibration q] (c : C) :
    (monomorphisms SSet.{u}).rlp (eval q φ c) :=
  coCartesianLifts.rlp_eval (IsInitial.nerveContraction Under.mkIdInitial).h
    (IsInitial.nerveContraction Under.mkIdInitial).h₀
    (IsInitial.nerveContraction Under.mkIdInitial).h₁
    (IsInitial.lift_const_nerveContraction_h Under.mkIdInitial) _

/-- The maps of the strict model correspond to coCartesian transport of the fibres. -/
theorem exists_isEquivalence_map_eval [InnerFibration q] {c c' : C} (f : c ⟶ c')
    (F : CoCartesianTransport q ((nerve.edgeMk f).map φ)) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (eval q φ c ≫ F.functor))
      ((ihomObj₀Equiv _ _).symm ((strictModelAlong q φ).map f ≫ eval q φ c')),
        α.IsEquivalence := by
  let e : Under.mk (𝟙 c) ⟶ (Under.map f).obj (Under.mk (𝟙 c')) := Under.homMk f
  have h : (strictModelAlong q φ).map f ≫ eval q φ c' = coCartesianLifts.eval q
      (φ := nerveMap (Under.forget c) ≫ φ)
      (nerveEquiv.symm ((Under.map f).obj (Under.mk (𝟙 c')))) rfl :=
    coCartesianLifts.restrict_comp_eval (q := q) (φ := nerveMap (Under.forget c) ≫ φ)
      (φ' := nerveMap (Under.forget c') ≫ φ) (nerveMap (Under.map f)) rfl
      (nerveEquiv.symm (Under.mk (𝟙 c'))) rfl
  rw [h]
  exact coCartesianLifts.exists_isEquivalence_eval (q := q) (φ := nerveMap (Under.forget c) ≫ φ)
    (nerve.edgeMk e) (e' := (nerve.edgeMk f).map φ)
    ((congrArg (φ.app _) ((Edge.map_edge _ _).symm.trans
      ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap _ _)).trans (Edge.ofEq_edge _ _ _)))).trans
        (Edge.map_edge _ _).symm) rfl rfl F

end strictModelAlong

end

variable {E : SSet.{u}} (q : E ⟶ nerve C)

/-- The strict model of a coCartesian fibration over the nerve of a category. -/
@[expose]
def strictModel : C ⥤ SSet.{u} := strictModelAlong q (𝟙 _)

namespace strictModel

lemma obj_eq (c : C) : (strictModel q).obj c = coCartesianLifts q (nerveMap (Under.forget c)) :=
  (rfl)

instance [InnerFibration q] (c : C) : Quasicategory ((strictModel q).obj c) :=
  inferInstanceAs (Quasicategory ((strictModelAlong q (𝟙 _)).obj c))

/-- Evaluation at the identity of `c`. -/
@[expose]
def eval (c : C) : (strictModel q).obj c ⟶ fiber q (nerveEquiv.symm c) :=
  strictModelAlong.eval q (𝟙 _) c

theorem rlp_eval [CoCartesianFibration q] (c : C) : (monomorphisms SSet.{u}).rlp (eval q c) :=
  strictModelAlong.rlp_eval q (𝟙 _) c

/-- The maps of the strict model correspond to coCartesian transport of the fibres. -/
theorem exists_isEquivalence_map_eval [InnerFibration q] {c c' : C} (f : c ⟶ c')
    (F : CoCartesianTransport q (nerve.edgeMk f)) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (eval q c ≫ F.functor))
      ((ihomObj₀Equiv _ _).symm ((strictModel q).map f ≫ eval q c')), α.IsEquivalence :=
  strictModelAlong.exists_isEquivalence_map_eval q (𝟙 _) f F

end strictModel

end SSet
