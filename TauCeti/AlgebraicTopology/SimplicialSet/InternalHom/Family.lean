/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# Functors over a family of maps

Let `q : X ⟶ B` be a map of simplicial sets and `f : K × Z ⟶ B` a family of maps `K ⟶ B` with
parameters in `Z`. The simplicial set `SSet.ihomFamily q f` over `Z` has as fibre over a vertex `z`
the functors `K ⟶ X` over `f (-, z)`. It is the pullback of `Fun(K, X) ⟶ Fun(K, B)` along the map
`Z ⟶ Fun(K, B)`. A map from `W` to it is a map `W ⟶ Z` together with a map `K × W ⟶ X` over `B`.
For `Z` a point this is `SSet.ihomOver`.

## Main definitions

* `SSet.ihomFamily q f`: the functors to `X` over the family `f`.
* `SSet.ihomFamily.π`, `SSet.ihomFamily.ev`: the projection to the parameters and the evaluation.
* `SSet.ihomFamily.lift`: the universal property.
* `SSet.ihomFamily.restr`: restriction along a map `K' ⟶ K`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X B K K' K'' Z W W' : SSet.{u}}

/-- For `q : X ⟶ B` and `f : K × Z ⟶ B`, the simplicial set over `Z` whose fibre over `z` consists
of the maps `K ⟶ X` over `f (-, z)`. -/
noncomputable def ihomFamily (q : X ⟶ B) (f : K ⊗ Z ⟶ B) : SSet.{u} :=
  pullback ((ihom K).map q) (curry f)

namespace ihomFamily

variable (q : X ⟶ B) (f : K ⊗ Z ⟶ B)

/-- The projection to the parameters. -/
noncomputable def π : ihomFamily q f ⟶ Z :=
  pullback.snd _ _

/-- The underlying functor. -/
noncomputable def toIhom : ihomFamily q f ⟶ (ihom K).obj X :=
  pullback.fst _ _

lemma isPullback : IsPullback (toIhom q f) (π q f) ((ihom K).map q) (curry f) :=
  .of_hasPullback _ _

/-- The evaluation. -/
noncomputable def ev : K ⊗ ihomFamily q f ⟶ X :=
  uncurry (toIhom q f)

@[reassoc]
lemma ev_comp : ev q f ≫ q = K ◁ π q f ≫ f := by
  rw [ev, ← uncurry_natural_right, (isPullback q f).w, uncurry_natural_left, uncurry_curry]

variable {q f}

/-- A map to `SSet.ihomFamily q f` from a map to the parameters and a family of functors over it. -/
noncomputable def lift (z : W ⟶ Z) (g : K ⊗ W ⟶ X) (h : g ≫ q = K ◁ z ≫ f) : W ⟶ ihomFamily q f :=
  (isPullback q f).lift (curry g) z (by rw [← curry_natural_right, h, curry_natural_left])

@[reassoc (attr := simp)]
lemma lift_π (z : W ⟶ Z) (g : K ⊗ W ⟶ X) (h : g ≫ q = K ◁ z ≫ f) : lift z g h ≫ π q f = z :=
  (isPullback q f).lift_snd _ _ _

@[reassoc (attr := simp)]
lemma lift_toIhom (z : W ⟶ Z) (g : K ⊗ W ⟶ X) (h : g ≫ q = K ◁ z ≫ f) :
    lift z g h ≫ toIhom q f = curry g :=
  (isPullback q f).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma whiskerLeft_lift_ev (z : W ⟶ Z) (g : K ⊗ W ⟶ X) (h : g ≫ q = K ◁ z ≫ f) :
    K ◁ lift z g h ≫ ev q f = g := by
  rw [ev, ← uncurry_natural_left, lift_toIhom, uncurry_curry]

lemma uncurry_comp_toIhom (a : W ⟶ ihomFamily q f) : uncurry (a ≫ toIhom q f) = K ◁ a ≫ ev q f :=
  uncurry_natural_left _ _

lemma hom_ext {a b : W ⟶ ihomFamily q f} (h : a ≫ π q f = b ≫ π q f)
    (h' : K ◁ a ≫ ev q f = K ◁ b ≫ ev q f) : a = b :=
  (isPullback q f).hom_ext (uncurry_injective (by
    rw [uncurry_comp_toIhom, uncurry_comp_toIhom, h'])) h

lemma comp_lift (w : W' ⟶ W) (z : W ⟶ Z) (g : K ⊗ W ⟶ X) (h : g ≫ q = K ◁ z ≫ f) :
    w ≫ lift z g h = lift (w ≫ z) (K ◁ w ≫ g) (by simp [h]) :=
  hom_ext (by simp) (by simp)

variable (q) in
/-- Restriction of functors along a map `j : K' ⟶ K`. -/
noncomputable def restr (j : K' ⟶ K) {f : K ⊗ Z ⟶ B} {f' : K' ⊗ Z ⟶ B} (h : f' = j ▷ Z ≫ f) :
    ihomFamily q f ⟶ ihomFamily q f' :=
  lift (π q f) (j ▷ _ ≫ ev q f) (by rw [Category.assoc, ev_comp, h, whisker_exchange_assoc])

variable {f' : K' ⊗ Z ⟶ B} {f'' : K'' ⊗ Z ⟶ B}

@[reassoc (attr := simp)]
lemma restr_π (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) : restr q j h ≫ π q f' = π q f :=
  lift_π _ _ _

@[reassoc (attr := simp)]
lemma whiskerLeft_restr_ev (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) :
    K' ◁ restr q j h ≫ ev q f' = j ▷ _ ≫ ev q f :=
  whiskerLeft_lift_ev _ _ _

@[reassoc]
lemma restr_toIhom (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) :
    restr q j h ≫ toIhom q f' = toIhom q f ≫ (pre j).app X := by
  rw [restr, lift_toIhom, ev, ← curry_pre_app, curry_uncurry]

@[reassoc]
lemma restr_restr (j : K' ⟶ K) (j' : K'' ⟶ K') (h : f' = j ▷ Z ≫ f) (h' : f'' = j' ▷ Z ≫ f')
    (h'' : f'' = (j' ≫ j) ▷ Z ≫ f) :
    restr q j h ≫ restr q j' h' = restr q (j' ≫ j) h'' :=
  hom_ext (by simp) (by simp [whisker_exchange_assoc])

lemma restr_id (h : f = 𝟙 K ▷ Z ≫ f) : restr q (𝟙 K) h = 𝟙 _ :=
  hom_ext (by simp) (by simp)

end ihomFamily

end SSet
