/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Effectiveness of a descent datum is local on the base

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a prestack for a Grothendieck topology `J`, let
`f i : X i ⟶ S` be a family of morphisms and `D` a descent datum for `F` relative to `f`. The
datum `D` is *effective* if it lies in the essential image of `F.toDescentData f`. This file shows
that effectiveness of the single datum `D` may be checked locally on `S`: if `v a : V a ⟶ S` is a
`J`-covering family for which `F` has effective descent, and the restriction of `D` over each
`V a` is effective, then `D` is effective.

The restriction of `D` over `V a` is taken with Mathlib's `DescentData.pullFunctor`. In the main
statement it is a descent datum relative to an arbitrary `J`-covering family `g a j : W a j ⟶ V a`
with morphisms `p a j : W a j ⟶ X (α a j)` over `v a`; the special case of the base change of `f`
along `v a` is stated separately. No assumption is made on the family `f` itself.

This is the version for a single descent datum of the base-change locality of effective descent,
`CategoryTheory.Pseudofunctor.IsStackFor.of_pullback`, which assumes that all descent data over
the `V a` are effective.

## Main results

* `CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_of_pullFunctor`: a descent
  datum relative to `f` whose restrictions to `J`-covering families of the `V a` are effective is
  effective.
* `CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_of_pullback`: the case of the
  base changes `pullback.snd (f i) (v a)` of a `J`-covering family `f`.

## Implementation notes

Let `P a` be an object over `V a` with an isomorphism `e a` from its canonical descent datum to the
restriction of `D`. Over an object `Z` mapping to `W a₁ j₁` and to `W a₂ j₂`, compatibly with the
maps to `S`, the components of `e a₁` and of the inverse of `e a₂` and the gluing morphism of `D`
compose to a morphism between the pullbacks of `P a₁` and `P a₂` to `Z`. It does not depend on the
two maps from `Z`, so these morphisms glue, as `F` is a prestack, to a descent datum relative to
`v` with objects `P a`. An object `N` over `S` inducing this descent datum also induces `D`: the
comparison is made after restriction to the family `g a j ≫ v a`, along which the restriction of
descent data is fully faithful (Mathlib's `DescentData.fullyFaithfulPullFunctor`).

## References

* Jean Giraud, *Cohomologie non abélienne*, Chapter II, §1.2.
* The Stacks Project, Section 8.4, *Stacks*, Tag 026F.
-/

public section

universe t t' t'' v' v u' u

open CategoryTheory Limits Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.DescentData

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {S : C} {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S}
  {κ : Type t'} {V : κ → C} {v : ∀ a, V a ⟶ S}
  {ι' : κ → Type t''} {W : ∀ a, ι' a → C} {g : ∀ a j, W a j ⟶ V a}
  {α : ∀ a, ι' a → ι} {p : ∀ a j, W a j ⟶ X (α a j)}

namespace LocalEssImage

variable (w : ∀ a j, p a j ≫ f (α a j) = g a j ≫ v a) (D : F.DescentData f)
  (P : ∀ a, F.obj (.mk (op (V a))))
  (e : ∀ a, (F.toDescentData (g a)).obj (P a) ≅ (pullFunctor F (w a)).obj D)

/-- The component at `j` of the trivialization `e a`, as an isomorphism from the pullback of `P a`
to the pullback of `D.obj (α a j)` to `W a j`. -/
private def triv (a : κ) (j : ι' a) :
    (F.map (g a j).op.toLoc).toFunctor.obj (P a) ≅
      (F.map (p a j).op.toLoc).toFunctor.obj (D.obj (α a j)) :=
  isoApp (e a) j

/-- The component at `j` of the trivialization `e a`, pulled back along `c : Z ⟶ W a j`: a
morphism from the pullback of `P a` to the pullback of `D.obj (α a j)`. -/
private def fwd {a : κ} {j : ι' a} {Z : C} (c : Z ⟶ W a j) (z : Z ⟶ V a) (x : Z ⟶ X (α a j))
    (hz : c ≫ g a j = z) (hx : c ≫ p a j = x) :
    (F.map z.op.toLoc).toFunctor.obj (P a) ⟶ (F.map x.op.toLoc).toFunctor.obj (D.obj (α a j)) :=
  pullHom (triv w D P e a j).hom c z x hz hx

/-- The component at `j` of the inverse of the trivialization `e a`, pulled back along
`c : Z ⟶ W a j`. -/
private def bwd {a : κ} {j : ι' a} {Z : C} (c : Z ⟶ W a j) (z : Z ⟶ V a) (x : Z ⟶ X (α a j))
    (hz : c ≫ g a j = z) (hx : c ≫ p a j = x) :
    (F.map x.op.toLoc).toFunctor.obj (D.obj (α a j)) ⟶ (F.map z.op.toLoc).toFunctor.obj (P a) :=
  pullHom (triv w D P e a j).inv c x z hx hz

@[reassoc]
private lemma fwd_bwd {a : κ} {j : ι' a} {Z : C} (c : Z ⟶ W a j) (z : Z ⟶ V a)
    (x : Z ⟶ X (α a j)) (hz : c ≫ g a j = z) (hx : c ≫ p a j = x) :
    fwd w D P e c z x hz hx ≫ bwd w D P e c z x hz hx = 𝟙 _ := by
  rw [fwd, bwd, ← pullHom_comp, Iso.hom_inv_id, pullHom_id_self]

@[reassoc]
private lemma bwd_fwd {a : κ} {j : ι' a} {Z : C} (c : Z ⟶ W a j) (z : Z ⟶ V a)
    (x : Z ⟶ X (α a j)) (hz : c ≫ g a j = z) (hx : c ≫ p a j = x) :
    bwd w D P e c z x hz hx ≫ fwd w D P e c z x hz hx = 𝟙 _ := by
  rw [fwd, bwd, ← pullHom_comp, Iso.inv_hom_id, pullHom_id_self]

private lemma pullHom_fwd {a : κ} {j : ι' a} {Z : C} (c : Z ⟶ W a j) (z : Z ⟶ V a)
    (x : Z ⟶ X (α a j)) (hz : c ≫ g a j = z) (hx : c ≫ p a j = x) {Z' : C} (r : Z' ⟶ Z)
    (c' : Z' ⟶ W a j) (z' : Z' ⟶ V a) (x' : Z' ⟶ X (α a j)) (hc' : r ≫ c = c')
    (hz' : r ≫ z = z') (hx' : r ≫ x = x') :
    pullHom (fwd w D P e c z x hz hx) r z' x' hz' hx' =
      fwd w D P e c' z' x' (by rw [← hc', Category.assoc, hz, hz'])
        (by rw [← hc', Category.assoc, hx, hx']) := by
  subst hc'
  exact pullHom_pullHom _ _ _ _ _ _ _

private lemma pullHom_bwd {a : κ} {j : ι' a} {Z : C} (c : Z ⟶ W a j) (z : Z ⟶ V a)
    (x : Z ⟶ X (α a j)) (hz : c ≫ g a j = z) (hx : c ≫ p a j = x) {Z' : C} (r : Z' ⟶ Z)
    (c' : Z' ⟶ W a j) (z' : Z' ⟶ V a) (x' : Z' ⟶ X (α a j)) (hc' : r ≫ c = c')
    (hz' : r ≫ z = z') (hx' : r ≫ x = x') :
    pullHom (bwd w D P e c z x hz hx) r x' z' hx' hz' =
      bwd w D P e c' z' x' (by rw [← hc', Category.assoc, hz, hz'])
        (by rw [← hc', Category.assoc, hx, hx']) := by
  subst hc'
  exact pullHom_pullHom _ _ _ _ _ _ _

/-- The compatibility of the components of the trivialization `e a` with the gluing morphisms of
`D`, over an object mapping to `W a j` and to `W a j'` compatibly with the maps to `V a`. -/
private lemma triv_hom_comm {a : κ} {j j' : ι' a} {Z : C} (c : Z ⟶ W a j) (c' : Z ⟶ W a j')
    (z : Z ⟶ V a) (x : Z ⟶ X (α a j)) (x' : Z ⟶ X (α a j')) (q : Z ⟶ S)
    (hz : c ≫ g a j = z) (hz' : c' ≫ g a j' = z) (hx : c ≫ p a j = x) (hx' : c' ≫ p a j' = x')
    (hq : z ≫ v a = q) :
    (F.map c.op.toLoc).toFunctor.map (triv w D P e a j).hom ≫
        (F.compIso (p a j).op c.op x.op (by rw [← op_comp, hx]) (D.obj (α a j))).inv ≫
        D.hom q x x' (by rw [← hx, Category.assoc, w, reassoc_of% hz, hq])
          (by rw [← hx', Category.assoc, w, reassoc_of% hz', hq]) ≫
        (F.compIso (p a j').op c'.op x'.op (by rw [← op_comp, hx']) (D.obj (α a j'))).hom =
      (F.compIso (g a j).op c.op z.op (by rw [← op_comp, hz]) (P a)).inv ≫
        (F.compIso (g a j').op c'.op z.op (by rw [← op_comp, hz']) (P a)).hom ≫
        (F.map c'.op.toLoc).toFunctor.map (triv w D P e a j').hom := by
  have h := isoApp_hom_comm (e a) z c c' hz hz'
  rw [pullFunctor_obj_hom_eq (w a) D z c c' q x x' hz hz' hq hx hx',
    toDescentData_obj_hom z c c' hz hz'] at h
  exact h.trans (Category.assoc _ _ _)

/-- The pullbacks of two components of the trivialization `e a` to an object over `V a` differ
by the gluing morphism of `D`. -/
@[reassoc]
private lemma fwd_comp_hom {a : κ} {j j' : ι' a} {Z : C} (c : Z ⟶ W a j) (c' : Z ⟶ W a j')
    (z : Z ⟶ V a) (x : Z ⟶ X (α a j)) (x' : Z ⟶ X (α a j')) (q : Z ⟶ S)
    (hz : c ≫ g a j = z) (hz' : c' ≫ g a j' = z) (hx : c ≫ p a j = x) (hx' : c' ≫ p a j' = x')
    (hq : z ≫ v a = q) :
    fwd w D P e c z x hz hx ≫ D.hom q x x' (by rw [← hx, Category.assoc, w, reassoc_of% hz, hq])
        (by rw [← hx', Category.assoc, w, reassoc_of% hz', hq]) =
      fwd w D P e c' z x' hz' hx' := by
  rw [fwd, fwd, pullHom_eq_compIso, pullHom_eq_compIso,
    ← cancel_mono (F.compIso (p a j').op c'.op x'.op (by rw [← op_comp, hx']) (D.obj _)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [triv_hom_comm w D P e c c' z x x' q hz hz' hx hx' hq, Iso.hom_inv_id_assoc]

@[reassoc]
private lemma hom_comp_bwd {a : κ} {j j' : ι' a} {Z : C} (c : Z ⟶ W a j) (c' : Z ⟶ W a j')
    (z : Z ⟶ V a) (x : Z ⟶ X (α a j)) (x' : Z ⟶ X (α a j')) (q : Z ⟶ S)
    (hz : c ≫ g a j = z) (hz' : c' ≫ g a j' = z) (hx : c ≫ p a j = x) (hx' : c' ≫ p a j' = x')
    (hq : z ≫ v a = q) :
    D.hom q x x' (by rw [← hx, Category.assoc, w, reassoc_of% hz, hq])
        (by rw [← hx', Category.assoc, w, reassoc_of% hz', hq]) ≫ bwd w D P e c' z x' hz' hx' =
      bwd w D P e c z x hz hx := by
  have h := fwd_comp_hom_assoc w D P e c c' z x x' q hz hz' hx hx' hq (bwd w D P e c' z x' hz' hx')
  rw [fwd_bwd] at h
  rw [← Category.id_comp (D.hom q x x' _ _ ≫ _), ← bwd_fwd w D P e c z x hz hx, Category.assoc, h,
    Category.comp_id]

/-- The transition morphism from the pullback of `P a₁` to the pullback of `P a₂` over an object
`Z` mapping to `W a₁ j₁` and `W a₂ j₂` compatibly with the maps to `S`. -/
private def loc {a₁ a₂ : κ} {j₁ : ι' a₁} {j₂ : ι' a₂} {Z : C} (c₁ : Z ⟶ W a₁ j₁)
    (c₂ : Z ⟶ W a₂ j₂) (z₁ : Z ⟶ V a₁) (z₂ : Z ⟶ V a₂) (x₁ : Z ⟶ X (α a₁ j₁))
    (x₂ : Z ⟶ X (α a₂ j₂)) (q : Z ⟶ S) (hz₁ : c₁ ≫ g a₁ j₁ = z₁) (hz₂ : c₂ ≫ g a₂ j₂ = z₂)
    (hx₁ : c₁ ≫ p a₁ j₁ = x₁) (hx₂ : c₂ ≫ p a₂ j₂ = x₂) (hq₁ : z₁ ≫ v a₁ = q)
    (hq₂ : z₂ ≫ v a₂ = q) :
    (F.map z₁.op.toLoc).toFunctor.obj (P a₁) ⟶ (F.map z₂.op.toLoc).toFunctor.obj (P a₂) :=
  fwd w D P e c₁ z₁ x₁ hz₁ hx₁ ≫
    D.hom q x₁ x₂ (by rw [← hx₁, Category.assoc, w, reassoc_of% hz₁, hq₁])
      (by rw [← hx₂, Category.assoc, w, reassoc_of% hz₂, hq₂]) ≫
    bwd w D P e c₂ z₂ x₂ hz₂ hx₂

/-- The transition morphism `loc` does not depend on the maps to the `W a j`. -/
private lemma loc_congr {a₁ a₂ : κ} {j₁ j₁' : ι' a₁} {j₂ j₂' : ι' a₂} {Z : C}
    (c₁ : Z ⟶ W a₁ j₁) (c₂ : Z ⟶ W a₂ j₂) (c₁' : Z ⟶ W a₁ j₁') (c₂' : Z ⟶ W a₂ j₂')
    (z₁ : Z ⟶ V a₁) (z₂ : Z ⟶ V a₂) (x₁ : Z ⟶ X (α a₁ j₁)) (x₂ : Z ⟶ X (α a₂ j₂))
    (x₁' : Z ⟶ X (α a₁ j₁')) (x₂' : Z ⟶ X (α a₂ j₂')) (q q' : Z ⟶ S)
    (hz₁ : c₁ ≫ g a₁ j₁ = z₁) (hz₂ : c₂ ≫ g a₂ j₂ = z₂) (hx₁ : c₁ ≫ p a₁ j₁ = x₁)
    (hx₂ : c₂ ≫ p a₂ j₂ = x₂) (hz₁' : c₁' ≫ g a₁ j₁' = z₁) (hz₂' : c₂' ≫ g a₂ j₂' = z₂)
    (hx₁' : c₁' ≫ p a₁ j₁' = x₁') (hx₂' : c₂' ≫ p a₂ j₂' = x₂') (hq₁ : z₁ ≫ v a₁ = q)
    (hq₂ : z₂ ≫ v a₂ = q) (hq₁' : z₁ ≫ v a₁ = q') (hq₂' : z₂ ≫ v a₂ = q') :
    loc w D P e c₁ c₂ z₁ z₂ x₁ x₂ q hz₁ hz₂ hx₁ hx₂ hq₁ hq₂ =
      loc w D P e c₁' c₂' z₁ z₂ x₁' x₂' q' hz₁' hz₂' hx₁' hx₂' hq₁' hq₂' := by
  obtain rfl : q = q' := hq₁.symm.trans hq₁'
  rw [loc, loc, ← fwd_comp_hom w D P e c₁ c₁' z₁ x₁ x₁' q hz₁ hz₁' hx₁ hx₁' hq₁,
    ← hom_comp_bwd w D P e c₂' c₂ z₂ x₂' x₂ q hz₂' hz₂ hx₂' hx₂ hq₂]
  simp only [Category.assoc, hom_comp_assoc]

private lemma pullHom_loc {a₁ a₂ : κ} {j₁ : ι' a₁} {j₂ : ι' a₂} {Z : C} (c₁ : Z ⟶ W a₁ j₁)
    (c₂ : Z ⟶ W a₂ j₂) (z₁ : Z ⟶ V a₁) (z₂ : Z ⟶ V a₂) (x₁ : Z ⟶ X (α a₁ j₁))
    (x₂ : Z ⟶ X (α a₂ j₂)) (q : Z ⟶ S) (hz₁ : c₁ ≫ g a₁ j₁ = z₁) (hz₂ : c₂ ≫ g a₂ j₂ = z₂)
    (hx₁ : c₁ ≫ p a₁ j₁ = x₁) (hx₂ : c₂ ≫ p a₂ j₂ = x₂) (hq₁ : z₁ ≫ v a₁ = q)
    (hq₂ : z₂ ≫ v a₂ = q) {Z' : C} (r : Z' ⟶ Z) (z₁' : Z' ⟶ V a₁) (z₂' : Z' ⟶ V a₂)
    (hz₁' : r ≫ z₁ = z₁') (hz₂' : r ≫ z₂ = z₂') :
    pullHom (loc w D P e c₁ c₂ z₁ z₂ x₁ x₂ q hz₁ hz₂ hx₁ hx₂ hq₁ hq₂) r z₁' z₂' hz₁' hz₂' =
      loc w D P e (r ≫ c₁) (r ≫ c₂) z₁' z₂' (r ≫ x₁) (r ≫ x₂) (r ≫ q)
        (by rw [Category.assoc, hz₁, hz₁']) (by rw [Category.assoc, hz₂, hz₂'])
        (by rw [Category.assoc, hx₁]) (by rw [Category.assoc, hx₂])
        (by rw [← hz₁', Category.assoc, hq₁]) (by rw [← hz₂', Category.assoc, hq₂]) := by
  have h₁ : x₁ ≫ f (α a₁ j₁) = q := by rw [← hx₁, Category.assoc, w, reassoc_of% hz₁, hq₁]
  have h₂ : x₂ ≫ f (α a₂ j₂) = q := by rw [← hx₂, Category.assoc, w, reassoc_of% hz₂, hq₂]
  rw [loc, loc, pullHom_comp _ _ r z₁' (r ≫ x₁) z₂' hz₁' rfl hz₂',
    pullHom_comp _ _ r (r ≫ x₁) (r ≫ x₂) z₂' rfl rfl hz₂',
    pullHom_fwd w D P e c₁ z₁ x₁ hz₁ hx₁ r (r ≫ c₁) z₁' (r ≫ x₁) rfl hz₁' rfl,
    pullHom_bwd w D P e c₂ z₂ x₂ hz₂ hx₂ r (r ≫ c₂) z₂' (r ≫ x₂) rfl hz₂' rfl,
    D.pullHom_hom r q (r ≫ q) rfl x₁ x₂ h₁ h₂ (r ≫ x₁) (r ≫ x₂) rfl rfl]

private lemma loc_self {a : κ} {j₁ j₂ : ι' a} {Z : C} (c₁ : Z ⟶ W a j₁) (c₂ : Z ⟶ W a j₂)
    (z : Z ⟶ V a) (x₁ : Z ⟶ X (α a j₁)) (x₂ : Z ⟶ X (α a j₂)) (q : Z ⟶ S)
    (hz₁ : c₁ ≫ g a j₁ = z) (hz₂ : c₂ ≫ g a j₂ = z) (hx₁ : c₁ ≫ p a j₁ = x₁)
    (hx₂ : c₂ ≫ p a j₂ = x₂) (hq : z ≫ v a = q) :
    loc w D P e c₁ c₂ z z x₁ x₂ q hz₁ hz₂ hx₁ hx₂ hq hq = 𝟙 _ := by
  rw [loc, fwd_comp_hom_assoc w D P e c₁ c₂ z x₁ x₂ q hz₁ hz₂ hx₁ hx₂ hq, fwd_bwd]

private lemma loc_comp {a₁ a₂ a₃ : κ} {j₁ : ι' a₁} {j₂ : ι' a₂} {j₃ : ι' a₃} {Z : C}
    (c₁ : Z ⟶ W a₁ j₁) (c₂ : Z ⟶ W a₂ j₂) (c₃ : Z ⟶ W a₃ j₃) (z₁ : Z ⟶ V a₁) (z₂ : Z ⟶ V a₂)
    (z₃ : Z ⟶ V a₃) (x₁ : Z ⟶ X (α a₁ j₁)) (x₂ : Z ⟶ X (α a₂ j₂)) (x₃ : Z ⟶ X (α a₃ j₃))
    (q : Z ⟶ S) (hz₁ : c₁ ≫ g a₁ j₁ = z₁) (hz₂ : c₂ ≫ g a₂ j₂ = z₂) (hz₃ : c₃ ≫ g a₃ j₃ = z₃)
    (hx₁ : c₁ ≫ p a₁ j₁ = x₁) (hx₂ : c₂ ≫ p a₂ j₂ = x₂) (hx₃ : c₃ ≫ p a₃ j₃ = x₃)
    (hq₁ : z₁ ≫ v a₁ = q) (hq₂ : z₂ ≫ v a₂ = q) (hq₃ : z₃ ≫ v a₃ = q) :
    loc w D P e c₁ c₂ z₁ z₂ x₁ x₂ q hz₁ hz₂ hx₁ hx₂ hq₁ hq₂ ≫
        loc w D P e c₂ c₃ z₂ z₃ x₂ x₃ q hz₂ hz₃ hx₂ hx₃ hq₂ hq₃ =
      loc w D P e c₁ c₃ z₁ z₃ x₁ x₃ q hz₁ hz₃ hx₁ hx₃ hq₁ hq₃ := by
  simp only [loc, Category.assoc, bwd_fwd_assoc, hom_comp_assoc]

variable {J : GrothendieckTopology C} [F.IsPrestack J]
  (hg : ∀ a, Sieve.ofArrows (W a) (g a) ∈ J (V a))

include hg in
/-- The transition morphisms `loc` glue to a morphism between the pullbacks of `P a₁` and `P a₂`
to any object mapping to `V a₁` and `V a₂` compatibly with the maps to `S`. -/
private lemma exists_pullHom_eq_loc {Y : C} (q : Y ⟶ S) {a₁ a₂ : κ} (y₁ : Y ⟶ V a₁)
    (y₂ : Y ⟶ V a₂) (hy₁ : y₁ ≫ v a₁ = q) (hy₂ : y₂ ≫ v a₂ = q) :
    ∃ φ : (F.map y₁.op.toLoc).toFunctor.obj (P a₁) ⟶ (F.map y₂.op.toLoc).toFunctor.obj (P a₂),
      ∀ ⦃T : C⦄ (r : T ⟶ Y) (z₁ : T ⟶ V a₁) (z₂ : T ⟶ V a₂) (q' : T ⟶ S) (hz₁ : r ≫ y₁ = z₁)
        (hz₂ : r ≫ y₂ = z₂) (hq' : r ≫ q = q') ⦃j₁ : ι' a₁⦄ ⦃j₂ : ι' a₂⦄ (c₁ : T ⟶ W a₁ j₁)
        (c₂ : T ⟶ W a₂ j₂) (hc₁ : c₁ ≫ g a₁ j₁ = z₁) (hc₂ : c₂ ≫ g a₂ j₂ = z₂),
        pullHom φ r z₁ z₂ hz₁ hz₂ =
          loc w D P e c₁ c₂ z₁ z₂ (c₁ ≫ p a₁ j₁) (c₂ ≫ p a₂ j₂) q' hc₁ hc₂ rfl rfl
            (by rw [← hz₁, Category.assoc, hy₁, hq'])
            (by rw [← hz₂, Category.assoc, hy₂, hq']) := by
  let R : Sieve Y := Sieve.pullback y₁ (Sieve.ofArrows (W a₁) (g a₁)) ⊓
    Sieve.pullback y₂ (Sieve.ofArrows (W a₂) (g a₂))
  have hR : R ∈ J Y :=
    J.intersection_covering (J.pullback_stable y₁ (hg a₁)) (J.pullback_stable y₂ (hg a₂))
  have H : ∀ ⦃T : C⦄ (r : T ⟶ Y), R r → ∃ (j₁ : ι' a₁) (c₁ : T ⟶ W a₁ j₁) (j₂ : ι' a₂)
      (c₂ : T ⟶ W a₂ j₂), c₁ ≫ g a₁ j₁ = r ≫ y₁ ∧ c₂ ≫ g a₂ j₂ = r ≫ y₂ := by
    rintro T r ⟨⟨_, c₁, _, ⟨j₁⟩, h₁⟩, ⟨_, c₂, _, ⟨j₂⟩, h₂⟩⟩
    exact ⟨j₁, c₁, j₂, c₂, h₁, h₂⟩
  choose j₁ c₁ j₂ c₂ hc₁ hc₂ using H
  obtain ⟨φ, hφ⟩ := IsPrestack.exists_pullHom_eq (F := F) (M₁ := P a₁) (M₂ := P a₂) hR
    (fun T r z₁ z₂ hz₁ hz₂ hr ↦ loc w D P e (c₁ r hr) (c₂ r hr) z₁ z₂ (c₁ r hr ≫ p a₁ _)
      (c₂ r hr ≫ p a₂ _) (r ≫ q) (by rw [hc₁, hz₁]) (by rw [hc₂, hz₂]) rfl rfl
      (by rw [← hz₁, Category.assoc, hy₁]) (by rw [← hz₂, Category.assoc, hy₂]))
    (fun T r z₁ z₂ hz₁ hz₂ hr T' s r' z₁' z₂' hz₁' hz₂' hr' hs ↦ by
      subst hs
      exact (pullHom_loc w D P e _ _ _ _ _ _ _ _ _ _ _ _ _ s z₁' z₂' _ _).trans
        (loc_congr w D P e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  refine ⟨φ, fun T r z₁ z₂ q' hz₁ hz₂ hq' j₁' j₂' c₁' c₂' hc₁' hc₂' ↦ ?_⟩
  have hr : R r := ⟨⟨_, c₁', g a₁ j₁', ⟨j₁'⟩, hc₁'.trans hz₁.symm⟩,
    ⟨_, c₂', g a₂ j₂', ⟨j₂'⟩, hc₂'.trans hz₂.symm⟩⟩
  subst hq'
  rw [hφ r z₁ z₂ hz₁ hz₂ hr]
  exact loc_congr w D P e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The gluing morphisms of the descent datum `glued`. -/
private noncomputable def gluedHom {Y : C} (q : Y ⟶ S) {a₁ a₂ : κ} (y₁ : Y ⟶ V a₁)
    (y₂ : Y ⟶ V a₂) (hy₁ : y₁ ≫ v a₁ = q) (hy₂ : y₂ ≫ v a₂ = q) :
    (F.map y₁.op.toLoc).toFunctor.obj (P a₁) ⟶ (F.map y₂.op.toLoc).toFunctor.obj (P a₂) :=
  (exists_pullHom_eq_loc w D P e hg q y₁ y₂ hy₁ hy₂).choose

private lemma pullHom_gluedHom {Y : C} (q : Y ⟶ S) {a₁ a₂ : κ} (y₁ : Y ⟶ V a₁)
    (y₂ : Y ⟶ V a₂) (hy₁ : y₁ ≫ v a₁ = q) (hy₂ : y₂ ≫ v a₂ = q) ⦃T : C⦄ (r : T ⟶ Y)
    (z₁ : T ⟶ V a₁) (z₂ : T ⟶ V a₂) (q' : T ⟶ S) (hz₁ : r ≫ y₁ = z₁) (hz₂ : r ≫ y₂ = z₂)
    (hq' : r ≫ q = q') ⦃j₁ : ι' a₁⦄ ⦃j₂ : ι' a₂⦄ (c₁ : T ⟶ W a₁ j₁) (c₂ : T ⟶ W a₂ j₂)
    (hc₁ : c₁ ≫ g a₁ j₁ = z₁) (hc₂ : c₂ ≫ g a₂ j₂ = z₂) :
    pullHom (gluedHom w D P e hg q y₁ y₂ hy₁ hy₂) r z₁ z₂ hz₁ hz₂ =
      loc w D P e c₁ c₂ z₁ z₂ (c₁ ≫ p a₁ j₁) (c₂ ≫ p a₂ j₂) q' hc₁ hc₂ rfl rfl
        (by rw [← hz₁, Category.assoc, hy₁, hq']) (by rw [← hz₂, Category.assoc, hy₂, hq']) :=
  (exists_pullHom_eq_loc w D P e hg q y₁ y₂ hy₁ hy₂).choose_spec r z₁ z₂ q' hz₁ hz₂ hq' c₁ c₂
    hc₁ hc₂

/-- The descent datum relative to `v` with objects `P a`, glued from the trivializations `e a` of
the restrictions of `D`. -/
private noncomputable def glued : F.DescentData v where
  obj := P
  hom Y q a₁ a₂ y₁ y₂ hy₁ hy₂ := gluedHom w D P e hg q y₁ y₂ hy₁ hy₂
  pullHom_hom Y' Y r q q' hq a₁ a₂ y₁ y₂ hy₁ hy₂ z₁ z₂ hz₁ hz₂ := by
    refine IsPrestack.pullHom_ext (J := J) (J.intersection_covering
      (J.pullback_stable z₁ (hg a₁)) (J.pullback_stable z₂ (hg a₂))) ?_
    rintro T s ⟨⟨_, c₁, _, ⟨j₁⟩, h₁⟩, ⟨_, c₂, _, ⟨j₂⟩, h₂⟩⟩
    rw [pullHom_pullHom,
      pullHom_gluedHom w D P e hg q y₁ y₂ hy₁ hy₂ (s ≫ r) (s ≫ z₁) (s ≫ z₂) (s ≫ q')
        (by rw [Category.assoc, hz₁]) (by rw [Category.assoc, hz₂]) (by rw [Category.assoc, hq])
        c₁ c₂ h₁ h₂,
      pullHom_gluedHom w D P e hg q' z₁ z₂ _ _ s (s ≫ z₁) (s ≫ z₂) (s ≫ q') rfl rfl rfl
        c₁ c₂ h₁ h₂]
  hom_self Y q a y hy := by
    refine IsPrestack.pullHom_ext (J := J) (J.pullback_stable y (hg a)) ?_
    rintro T s ⟨_, c, _, ⟨j⟩, h⟩
    rw [pullHom_gluedHom w D P e hg q y y hy hy s (s ≫ y) (s ≫ y) (s ≫ q) rfl rfl rfl c c h h,
      loc_self, pullHom_id_self]
  hom_comp Y q a₁ a₂ a₃ y₁ y₂ y₃ hy₁ hy₂ hy₃ := by
    refine IsPrestack.pullHom_ext (J := J) (J.intersection_covering
      (J.pullback_stable y₁ (hg a₁)) (J.intersection_covering (J.pullback_stable y₂ (hg a₂))
        (J.pullback_stable y₃ (hg a₃)))) ?_
    rintro T s ⟨⟨_, c₁, _, ⟨j₁⟩, h₁⟩, ⟨_, c₂, _, ⟨j₂⟩, h₂⟩, ⟨_, c₃, _, ⟨j₃⟩, h₃⟩⟩
    rw [pullHom_comp _ _ s (s ≫ y₁) (s ≫ y₂) (s ≫ y₃) rfl rfl rfl,
      pullHom_gluedHom w D P e hg q y₁ y₂ hy₁ hy₂ s (s ≫ y₁) (s ≫ y₂) (s ≫ q) rfl rfl rfl
        c₁ c₂ h₁ h₂,
      pullHom_gluedHom w D P e hg q y₂ y₃ hy₂ hy₃ s (s ≫ y₂) (s ≫ y₃) (s ≫ q) rfl rfl rfl
        c₂ c₃ h₂ h₃,
      pullHom_gluedHom w D P e hg q y₁ y₃ hy₁ hy₃ s (s ≫ y₁) (s ≫ y₃) (s ≫ q) rfl rfl rfl
        c₁ c₃ h₁ h₃, loc_comp]

/-- Over an object mapping to `W a₁ j₁` and `W a₂ j₂`, the gluing morphism of `glued` intertwines
the pullbacks of the components of `e a₁` and `e a₂`, up to the gluing morphism of `D`. -/
@[reassoc]
private lemma gluedHom_comp_fwd {Z : C} (q : Z ⟶ S) {a₁ a₂ : κ} {j₁ : ι' a₁} {j₂ : ι' a₂}
    (c₁ : Z ⟶ W a₁ j₁) (c₂ : Z ⟶ W a₂ j₂) (y₁ : Z ⟶ V a₁) (y₂ : Z ⟶ V a₂)
    (x₁ : Z ⟶ X (α a₁ j₁)) (x₂ : Z ⟶ X (α a₂ j₂)) (hy₁ : c₁ ≫ g a₁ j₁ = y₁)
    (hy₂ : c₂ ≫ g a₂ j₂ = y₂) (hx₁ : c₁ ≫ p a₁ j₁ = x₁) (hx₂ : c₂ ≫ p a₂ j₂ = x₂)
    (hq₁ : y₁ ≫ v a₁ = q) (hq₂ : y₂ ≫ v a₂ = q) :
    gluedHom w D P e hg q y₁ y₂ hq₁ hq₂ ≫ fwd w D P e c₂ y₂ x₂ hy₂ hx₂ =
      fwd w D P e c₁ y₁ x₁ hy₁ hx₁ ≫
        D.hom q x₁ x₂ (by rw [← hx₁, Category.assoc, w, reassoc_of% hy₁, hq₁])
          (by rw [← hx₂, Category.assoc, w, reassoc_of% hy₂, hq₂]) := by
  subst hx₁ hx₂
  have h := pullHom_gluedHom w D P e hg q y₁ y₂ hq₁ hq₂ (𝟙 Z) y₁ y₂ q (Category.id_comp _)
    (Category.id_comp _) (Category.id_comp _) c₁ c₂ hy₁ hy₂
  rw [pullHom_id] at h
  rw [h, loc, Category.assoc, Category.assoc, bwd_fwd, Category.comp_id]

/-- The component at `a` of an isomorphism `β` from the descent datum induced by an object `N`
over `S` to `glued`, as an isomorphism from the pullback of `N` to `P a`. -/
private noncomputable def descent (N : F.obj (.mk (op S)))
    (β : (F.toDescentData v).obj N ≅ glued w D P e hg) (a : κ) :
    (F.map (v a).op.toLoc).toFunctor.obj N ≅ P a :=
  isoApp β a

/-- The compatibility of the components of `β` with the gluing morphisms of `glued`. -/
@[reassoc]
private lemma descent_hom_comm (N : F.obj (.mk (op S)))
    (β : (F.toDescentData v).obj N ≅ glued w D P e hg) {Z : C} (q : Z ⟶ S) {a₁ a₂ : κ}
    (y₁ : Z ⟶ V a₁) (y₂ : Z ⟶ V a₂) (hy₁ : y₁ ≫ v a₁ = q) (hy₂ : y₂ ≫ v a₂ = q) :
    (F.map y₁.op.toLoc).toFunctor.map (descent w D P e hg N β a₁).hom ≫
        gluedHom w D P e hg q y₁ y₂ hy₁ hy₂ =
      (F.compIso (v a₁).op y₁.op q.op (by rw [← op_comp, hy₁]) N).inv ≫
        (F.compIso (v a₂).op y₂.op q.op (by rw [← op_comp, hy₂]) N).hom ≫
        (F.map y₂.op.toLoc).toFunctor.map (descent w D P e hg N β a₂).hom := by
  have h := isoApp_hom_comm β q y₁ y₂ hy₁ hy₂
  rw [toDescentData_obj_hom q y₁ y₂ hy₁ hy₂] at h
  exact h.trans (Category.assoc _ _ _)

/-- The components of the comparison isomorphism `descendIso`. -/
private noncomputable def descendIsoApp (N : F.obj (.mk (op S)))
    (β : (F.toDescentData v).obj N ≅ glued w D P e hg) (a : κ) (j : ι' a) :
    (F.map (g a j ≫ v a).op.toLoc).toFunctor.obj N ≅
      (F.map (p a j).op.toLoc).toFunctor.obj (D.obj (α a j)) :=
  F.compIso (v a).op (g a j).op (g a j ≫ v a).op rfl N ≪≫
    (F.map (g a j).op.toLoc).toFunctor.mapIso (descent w D P e hg N β a) ≪≫ triv w D P e a j

/-- The pullback of a component of `descendIso` along a morphism `c`, in terms of the pullback
`fwd` of the corresponding component of the trivialization. -/
private lemma map_descendIsoApp_hom (N : F.obj (.mk (op S)))
    (β : (F.toDescentData v).obj N ≅ glued w D P e hg) (a : κ) (j : ι' a) {Z : C}
    (c : Z ⟶ W a j) (y : Z ⟶ V a) (x : Z ⟶ X (α a j)) (q : Z ⟶ S) (hy : c ≫ g a j = y)
    (hx : c ≫ p a j = x) (hq : y ≫ v a = q) :
    (F.map c.op.toLoc).toFunctor.map (descendIsoApp w D P e hg N β a j).hom =
      (F.compIso (g a j ≫ v a).op c.op q.op
          (by rw [← op_comp, ← hq, ← hy, Category.assoc]) N).inv ≫
        (F.compIso (v a).op y.op q.op (by rw [← op_comp, hq]) N).hom ≫
        (F.map y.op.toLoc).toFunctor.map (descent w D P e hg N β a).hom ≫
        fwd w D P e c y x hy hx ≫
        (F.compIso (p a j).op c.op x.op (by rw [← op_comp, hx]) (D.obj _)).hom := by
  rw [fwd, pullHom_eq_compIso, descendIsoApp]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [F.compIso_hom_naturality_assoc (g a j).op c.op y.op (by rw [← op_comp, hy])
      (descent w D P e hg N β a).hom,
    ← F.compIso_hom_comp_map_compIso_hom_assoc (v a).op (g a j).op c.op (g a j ≫ v a).op y.op
      q.op rfl (by rw [← op_comp, hy]) (by rw [← op_comp, ← hq, ← hy, Category.assoc])
      (by rw [← op_comp, hq]) N, Iso.inv_hom_id_assoc]

/-- The components `descendIsoApp` are compatible with the gluing morphisms of `D` and of the
descent datum induced by `N`. -/
private lemma descendIsoApp_comm (N : F.obj (.mk (op S)))
    (β : (F.toDescentData v).obj N ≅ glued w D P e hg) {Z : C} (q : Z ⟶ S) {a₁ a₂ : κ}
    {j₁ : ι' a₁} {j₂ : ι' a₂} (c₁ : Z ⟶ W a₁ j₁) (c₂ : Z ⟶ W a₂ j₂)
    (hc₁ : c₁ ≫ g a₁ j₁ ≫ v a₁ = q) (hc₂ : c₂ ≫ g a₂ j₂ ≫ v a₂ = q) :
    (F.map c₁.op.toLoc).toFunctor.map (descendIsoApp w D P e hg N β a₁ j₁).hom ≫
        (F.compIso (p a₁ j₁).op c₁.op (c₁ ≫ p a₁ j₁).op rfl (D.obj (α a₁ j₁))).inv ≫
        D.hom q (c₁ ≫ p a₁ j₁) (c₂ ≫ p a₂ j₂) (by rw [Category.assoc, w, hc₁])
          (by rw [Category.assoc, w, hc₂]) ≫
        (F.compIso (p a₂ j₂).op c₂.op (c₂ ≫ p a₂ j₂).op rfl (D.obj (α a₂ j₂))).hom =
      ((F.compIso (g a₁ j₁ ≫ v a₁).op c₁.op q.op (by rw [← op_comp, hc₁]) N).inv ≫
        (F.compIso (g a₂ j₂ ≫ v a₂).op c₂.op q.op (by rw [← op_comp, hc₂]) N).hom) ≫
        (F.map c₂.op.toLoc).toFunctor.map (descendIsoApp w D P e hg N β a₂ j₂).hom := by
  have h₁ : (c₁ ≫ g a₁ j₁) ≫ v a₁ = q := by rw [Category.assoc, hc₁]
  have h₂ : (c₂ ≫ g a₂ j₂) ≫ v a₂ = q := by rw [Category.assoc, hc₂]
  rw [map_descendIsoApp_hom w D P e hg N β a₁ j₁ c₁ _ _ q rfl rfl h₁,
    map_descendIsoApp_hom w D P e hg N β a₂ j₂ c₂ _ _ q rfl rfl h₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.cancel_iso_inv_left]
  rw [← gluedHom_comp_fwd_assoc w D P e hg q c₁ c₂ _ _ _ _ rfl rfl rfl rfl h₁ h₂,
    descent_hom_comm_assoc w D P e hg N β q _ _ h₁ h₂, Iso.hom_inv_id_assoc]

/-- The isomorphism between the descent datum induced by `N` and the restriction of `D`, relative
to the family `g a j ≫ v a`, when `N` induces the descent datum `glued` relative to `v`. -/
private noncomputable def descendIso (N : F.obj (.mk (op S)))
    (β : (F.toDescentData v).obj N ≅ glued w D P e hg) :
    (F.toDescentData (fun aj : Σ a, ι' a ↦ g aj.1 aj.2 ≫ v aj.1)).obj N ≅
      (pullFunctor F (f := f) (p := 𝟙 S) (f' := fun aj : Σ a, ι' a ↦ g aj.1 aj.2 ≫ v aj.1)
        (α := fun aj ↦ α aj.1 aj.2) (p' := fun aj ↦ p aj.1 aj.2)
        (fun aj ↦ by rw [w, Category.comp_id])).obj D :=
  isoMk (fun aj ↦ descendIsoApp w D P e hg N β aj.1 aj.2) fun Z q aj₁ aj₂ c₁ c₂ hc₁ hc₂ ↦ by
    have h := descendIsoApp_comm w D P e hg N β q c₁ c₂ hc₁ hc₂
    rw [← pullFunctor_obj_hom_eq (p := 𝟙 S) (f' := fun aj : Σ a, ι' a ↦ g aj.1 aj.2 ≫ v aj.1)
        (α := fun aj ↦ α aj.1 aj.2) (p' := fun aj ↦ p aj.1 aj.2)
        (fun aj ↦ by rw [w, Category.comp_id]) D q c₁ c₂ q (c₁ ≫ p aj₁.1 aj₁.2)
        (c₂ ≫ p aj₂.1 aj₂.2) hc₁ hc₂ (Category.comp_id q) rfl rfl,
      ← toDescentData_obj_hom (f := fun aj : Σ a, ι' a ↦ g aj.1 aj.2 ≫ v aj.1) (M := N) q c₁ c₂
        hc₁ hc₂] at h
    exact h

end LocalEssImage

open LocalEssImage in
/-- **Effectiveness of a descent datum is local on the base.** Let `F` be a prestack for `J`, `D`
a descent datum relative to a family `f i : X i ⟶ S`, and `v a : V a ⟶ S` a `J`-covering family
for which `F` has effective descent. For every `a`, let `g a j : W a j ⟶ V a` be a `J`-covering
family with morphisms `p a j : W a j ⟶ X (α a j)` over `v a`. If the restriction of `D` to each
family `g a` is in the essential image of `F.toDescentData (g a)`, then `D` is in the essential
image of `F.toDescentData f`. -/
theorem essImage_toDescentData_of_pullFunctor {J : GrothendieckTopology C} [F.IsPrestack J]
    (hv : Sieve.ofArrows V v ∈ J S) (hv_stack : F.IsStackFor (.ofArrows V v))
    (hg : ∀ a, Sieve.ofArrows (W a) (g a) ∈ J (V a))
    (w : ∀ a j, p a j ≫ f (α a j) = g a j ≫ v a) (D : F.DescentData f)
    (hD : ∀ a, (F.toDescentData (g a)).essImage ((pullFunctor F (w a)).obj D)) :
    (F.toDescentData f).essImage D := by
  choose P hP using hD
  have e (a : κ) : (F.toDescentData (g a)).obj (P a) ≅ (pullFunctor F (w a)).obj D :=
    (hP a).some
  have := (isStackFor_ofArrows_iff F v).1 hv_stack
  let N := (F.toDescentData v).objPreimage (glued w D P e hg)
  let β := (F.toDescentData v).objObjPreimageIso (glued w D P e hg)
  have hh : Sieve.ofArrows _ (fun aj : Σ a, ι' a ↦ g aj.1 aj.2 ≫ v aj.1) ∈ J S := by
    rw [Sieve.ofArrows, ← Presieve.bindOfArrows_ofArrows v g]
    exact J.bindOfArrows hv hg
  have hw (aj : Σ a, ι' a) : p aj.1 aj.2 ≫ f (α aj.1 aj.2) = g aj.1 aj.2 ≫ v aj.1 :=
    w aj.1 aj.2
  exact ⟨N, ⟨(fullyFaithfulPullFunctor F hw hh).preimageIso
    ((toDescentDataCompPullFunctorIso F _).app N ≪≫
      (F.toDescentData _).mapIso ((Cat.Hom.toNatIso (F.mapId _)).app N) ≪≫
      descendIso w D P e hg N β)⟩⟩

/-- **Effectiveness of a descent datum is local on the base (pullback form).** Let `F` be a
prestack for `J`, `f` and `v` be `J`-covering families of `S` whose pointwise pullbacks exist,
and assume that `F` has effective descent for `v`. If the pullback along every `v a` of a descent
datum `D` relative to `f` is in the essential image of `F.toDescentData` for the base change of
`f` along `v a`, then `D` is in the essential image of `F.toDescentData f`. -/
theorem essImage_toDescentData_of_pullback {J : GrothendieckTopology C} [F.IsPrestack J]
    (hf : Sieve.ofArrows X f ∈ J S) (hv : Sieve.ofArrows V v ∈ J S)
    [∀ i a, HasPullback (f i) (v a)] (hv_stack : F.IsStackFor (.ofArrows V v))
    (D : F.DescentData f)
    (hD : ∀ a, (F.toDescentData (fun i ↦ pullback.snd (f i) (v a))).essImage
      ((pullFunctor F (p := v a) (p' := fun i ↦ pullback.fst (f i) (v a))
        (fun _ ↦ pullback.condition)).obj D)) :
    (F.toDescentData f).essImage D := by
  refine essImage_toDescentData_of_pullFunctor hv hv_stack (fun a ↦ ?_)
    (fun a i ↦ pullback.condition) D hD
  have : ∀ i, HasPullback (f i) (v a) := fun i ↦ inferInstance
  have h := J.pullback_stable (v a) hf
  rwa [Sieve.ofArrows, ← Sieve.pullbackArrows_comm, ← Presieve.ofArrows_pullback] at h

end CategoryTheory.Pseudofunctor.DescentData
