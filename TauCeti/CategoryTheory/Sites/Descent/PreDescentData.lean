/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Transition morphisms that become descent data after a base change

Let `F` be a pseudofunctor on a category `C`, let `f a : X a ⟶ S` be a family of morphisms with
pullbacks `P a b`, and let `obj a` be objects of `F` over objects `X₀ a` receiving maps
`t a : X a ⟶ X₀ a`. A family of *transition morphisms* is a family of morphisms
`hom a b` between the pullbacks of `obj a` and `obj b` to `P a b`, subject to no condition. Such
a family restricts to every object `Y` over `S` mapping to `X a` and `X b`
(`CategoryTheory.Pseudofunctor.PreDescentData.restrict`).

For a base change `p : S' ⟶ S` with a family `f' a : X' a ⟶ S'` over `f`, the transition
morphisms may satisfy the identity and cocycle laws on the objects over `S'` without satisfying
them over `S` (`CategoryTheory.Pseudofunctor.PreDescentData.IsCocycleOver`). They then define a
descent datum for `f'` (`CategoryTheory.Pseudofunctor.PreDescentData.IsCocycleOver.descentData`),
compatibly with further base change
(`CategoryTheory.Pseudofunctor.PreDescentData.IsCocycleOver.pullFunctorObjIso`).

The laws are equalities of morphisms of `F` over `X a` and over triple overlaps `Z a b c`, read
after pullback (`CategoryTheory.Pseudofunctor.PreDescentData.isCocycleOver_of_map_eq`,
`CategoryTheory.Pseudofunctor.PreDescentData.IsCocycleOver.map_restrict_comp_eq`). So they pass
from a limit `S''` of an inverse system to a finite stage `S'` of that system whenever equalities
of morphisms of `F` do. This is how a descent datum on the limit of an inverse system of schemes
is brought to a finite stage, in the proof of Stacks, Lemma 32.10.2 (01ZR), part (1).

`TauCeti.CategoryTheory.Sites.Descent.CofilteredLimit` carries this out for the cone points of
inverse systems indexed by a cofiltered category
(`CategoryTheory.Pseudofunctor.exists_toDescentData_obj_iso_of_cones`).

## Main declarations

* `CategoryTheory.Pseudofunctor.PreDescentData.restrict`: the restriction of transition
  morphisms on pullbacks to an object mapping to two members of the family.
* `CategoryTheory.Pseudofunctor.PreDescentData.IsCocycleOver`: the laws of a descent datum,
  after a base change.
* `CategoryTheory.Pseudofunctor.PreDescentData.IsCocycleOver.descentData`: the descent datum
  over the base change.
* `CategoryTheory.Pseudofunctor.PreDescentData.isCocycleOver_of_iso`: the laws hold when the
  base-changed transition morphisms are those of a descent datum, up to isomorphisms of objects.
* `CategoryTheory.Pseudofunctor.PreDescentData.isCocycleOver_of_map_eq`: the laws hold when
  finitely many equalities of morphisms hold after pullback.
* `CategoryTheory.Pseudofunctor.PreDescentData.IsCocycleOver.pullFunctorObjIso`: compatibility
  with composition of base changes.
-/

public section

universe t v' v u' u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

namespace LocallyDiscreteOpToCat

/-- Two local morphisms have the same restriction along `g` if and only if the pullback functor
of `g` identifies them. -/
lemma pullHom_eq_pullHom_iff ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ ψ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom φ g gf₁ gf₂ hgf₁ hgf₂ = pullHom ψ g gf₁ gf₂ hgf₁ hgf₂ ↔
      (F.map g.op.toLoc).toFunctor.map φ = (F.map g.op.toLoc).toFunctor.map ψ := by
  constructor
  · intro h
    rw [map_eq_pullHom φ g gf₁ gf₂ hgf₁ hgf₂, map_eq_pullHom ψ g gf₁ gf₂ hgf₁ hgf₂, h]
  · intro h
    simp only [pullHom, h]

/-- If the pullback functor of `g` identifies two local morphisms, so does the pullback functor
of every morphism factoring through `g`. -/
lemma map_eq_map_of_comp ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ ψ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    ⦃Y' Y'' : C⦄ (g : Y' ⟶ Y) (g' : Y'' ⟶ Y') (k : Y'' ⟶ Y) (hk : g' ≫ g = k)
    (h : (F.map g.op.toLoc).toFunctor.map φ = (F.map g.op.toLoc).toFunctor.map ψ) :
    (F.map k.op.toLoc).toFunctor.map φ = (F.map k.op.toLoc).toFunctor.map ψ := by
  subst hk
  rw [← pullHom_eq_pullHom_iff φ ψ (g' ≫ g) (g' ≫ g ≫ f₁) (g' ≫ g ≫ f₂) (Category.assoc _ _ _)
      (Category.assoc _ _ _),
    ← pullHom_pullHom φ g (g ≫ f₁) (g ≫ f₂) g' (g' ≫ g ≫ f₁) (g' ≫ g ≫ f₂) rfl rfl rfl rfl,
    ← pullHom_pullHom ψ g (g ≫ f₁) (g ≫ f₂) g' (g' ≫ g ≫ f₁) (g' ≫ g ≫ f₂) rfl rfl rfl rfl,
    (pullHom_eq_pullHom_iff φ ψ g (g ≫ f₁) (g ≫ f₂) rfl rfl).2 h]

/-- The restriction of a local morphism only depends on the morphism restricted along. -/
lemma pullHom_congr ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    ⦃Y' : C⦄ {g g' : Y' ⟶ Y} (h : g = g') (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom φ g gf₁ gf₂ hgf₁ hgf₂ = pullHom φ g' gf₁ gf₂ (h ▸ hgf₁) (h ▸ hgf₂) := by
  subst h
  rfl

end LocallyDiscreteOpToCat

/-! ### Transition morphisms defined after a base change -/

namespace PreDescentData

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ a, X a ⟶ S} {P : ι → ι → C}
  {p₁ : ∀ a b, P a b ⟶ X a} {p₂ : ∀ a b, P a b ⟶ X b}
  (hP : ∀ a b, IsPullback (p₁ a b) (p₂ a b) (f a) (f b))
  {X₀ : ι → C} {t : ∀ a, X a ⟶ X₀ a} {obj : ∀ a, F.obj (.mk (op (X₀ a)))}
  (hom : ∀ a b, (F.map (p₁ a b ≫ t a).op.toLoc).toFunctor.obj (obj a) ⟶
    (F.map (p₂ a b ≫ t b).op.toLoc).toFunctor.obj (obj b))

/-- The restriction of a family of transition morphisms, given on the pullbacks `P a b` of a
family `f a : X a ⟶ S` between objects pulled back along `t a : X a ⟶ X₀ a`, to an object `Y`
mapping compatibly to `X a` and `X b`. -/
noncomputable def restrict ⦃Y : C⦄ (q : Y ⟶ S) ⦃a b : ι⦄ (y₁ : Y ⟶ X a) (y₂ : Y ⟶ X b)
    (hy₁ : y₁ ≫ f a = q) (hy₂ : y₂ ≫ f b = q) (u₁ : Y ⟶ X₀ a) (u₂ : Y ⟶ X₀ b)
    (hu₁ : y₁ ≫ t a = u₁) (hu₂ : y₂ ≫ t b = u₂) :
    (F.map u₁.op.toLoc).toFunctor.obj (obj a) ⟶ (F.map u₂.op.toLoc).toFunctor.obj (obj b) :=
  pullHom (hom a b) ((hP a b).lift y₁ y₂ (hy₁.trans hy₂.symm)) u₁ u₂
    (by rw [← hu₁, IsPullback.lift_fst_assoc]) (by rw [← hu₂, IsPullback.lift_snd_assoc])

lemma restrict_eq_pullHom ⦃Y : C⦄ (q : Y ⟶ S) ⦃a b : ι⦄ (y₁ : Y ⟶ X a) (y₂ : Y ⟶ X b)
    (hy₁ : y₁ ≫ f a = q) (hy₂ : y₂ ≫ f b = q) (u₁ : Y ⟶ X₀ a) (u₂ : Y ⟶ X₀ b)
    (hu₁ : y₁ ≫ t a = u₁) (hu₂ : y₂ ≫ t b = u₂) (l : Y ⟶ P a b) (hl₁ : l ≫ p₁ a b = y₁)
    (hl₂ : l ≫ p₂ a b = y₂) :
    restrict hP hom q y₁ y₂ hy₁ hy₂ u₁ u₂ hu₁ hu₂ =
      pullHom (hom a b) l u₁ u₂ (by rw [← hu₁, ← hl₁, Category.assoc])
        (by rw [← hu₂, ← hl₂, Category.assoc]) := by
  obtain rfl : l = (hP a b).lift y₁ y₂ (hy₁.trans hy₂.symm) :=
    (hP a b).hom_ext (by rw [hl₁, IsPullback.lift_fst]) (by rw [hl₂, IsPullback.lift_snd])
  rfl

lemma pullHom_restrict ⦃Y : C⦄ (q : Y ⟶ S) ⦃a b : ι⦄ (y₁ : Y ⟶ X a) (y₂ : Y ⟶ X b)
    (hy₁ : y₁ ≫ f a = q) (hy₂ : y₂ ≫ f b = q) (u₁ : Y ⟶ X₀ a) (u₂ : Y ⟶ X₀ b)
    (hu₁ : y₁ ≫ t a = u₁) (hu₂ : y₂ ≫ t b = u₂) ⦃Y' : C⦄ (g : Y' ⟶ Y) (q' : Y' ⟶ S)
    (y₁' : Y' ⟶ X a) (y₂' : Y' ⟶ X b) (u₁' : Y' ⟶ X₀ a) (u₂' : Y' ⟶ X₀ b) (hq' : g ≫ q = q')
    (hy₁' : g ≫ y₁ = y₁') (hy₂' : g ≫ y₂ = y₂') (hu₁' : g ≫ u₁ = u₁') (hu₂' : g ≫ u₂ = u₂') :
    pullHom (restrict hP hom q y₁ y₂ hy₁ hy₂ u₁ u₂ hu₁ hu₂) g u₁' u₂' hu₁' hu₂' =
      restrict hP hom q' y₁' y₂' (by rw [← hy₁', ← hq', Category.assoc, hy₁])
        (by rw [← hy₂', ← hq', Category.assoc, hy₂]) u₁' u₂'
        (by rw [← hy₁', ← hu₁', Category.assoc, hu₁])
        (by rw [← hy₂', ← hu₂', Category.assoc, hu₂]) := by
  rw [restrict_eq_pullHom hP hom q' y₁' y₂' _ _ u₁' u₂' _ _
    (g ≫ (hP a b).lift y₁ y₂ (hy₁.trans hy₂.symm))
    (by rw [Category.assoc, IsPullback.lift_fst, hy₁'])
    (by rw [Category.assoc, IsPullback.lift_snd, hy₂']), restrict, pullHom_pullHom]

/-- The identity law holds after restriction along `g` as soon as the pullback functor of `g`
identifies the self-transition with the identity. -/
lemma restrict_self_of_map_eq ⦃Y : C⦄ (q : Y ⟶ S) ⦃a : ι⦄ (y : Y ⟶ X a) (hy : y ≫ f a = q)
    (u : Y ⟶ X₀ a) (hu : y ≫ t a = u) ⦃Y' : C⦄ (g : Y' ⟶ Y) (q' : Y' ⟶ S) (y' : Y' ⟶ X a)
    (u' : Y' ⟶ X₀ a) (hq' : g ≫ q = q') (hy' : g ≫ y = y') (hu' : g ≫ u = u')
    (h : (F.map g.op.toLoc).toFunctor.map (restrict hP hom q y y hy hy u u hu hu) =
      (F.map g.op.toLoc).toFunctor.map (𝟙 _)) :
    restrict hP hom q' y' y' (by rw [← hy', ← hq', Category.assoc, hy])
      (by rw [← hy', ← hq', Category.assoc, hy]) u' u'
      (by rw [← hy', ← hu', Category.assoc, hu]) (by rw [← hy', ← hu', Category.assoc, hu]) =
      𝟙 _ := by
  rw [← pullHom_restrict hP hom q y y hy hy u u hu hu g q' y' y' u' u' hq' hy' hy' hu' hu',
    (pullHom_eq_pullHom_iff _ (𝟙 _) g u' u' hu' hu').2 h, pullHom_id_self]

/-- The pullback functor of `g` identifies the self-transition with the identity if the identity
law holds after restriction along `g`. -/
lemma map_restrict_self_eq ⦃Y : C⦄ (q : Y ⟶ S) ⦃a : ι⦄ (y : Y ⟶ X a) (hy : y ≫ f a = q)
    (u : Y ⟶ X₀ a) (hu : y ≫ t a = u) ⦃Y' : C⦄ (g : Y' ⟶ Y) (q' : Y' ⟶ S) (y' : Y' ⟶ X a)
    (u' : Y' ⟶ X₀ a) (hq' : g ≫ q = q') (hy' : g ≫ y = y') (hu' : g ≫ u = u')
    (h : restrict hP hom q' y' y' (by rw [← hy', ← hq', Category.assoc, hy])
      (by rw [← hy', ← hq', Category.assoc, hy]) u' u'
      (by rw [← hy', ← hu', Category.assoc, hu]) (by rw [← hy', ← hu', Category.assoc, hu]) =
      𝟙 _) :
    (F.map g.op.toLoc).toFunctor.map (restrict hP hom q y y hy hy u u hu hu) =
      (F.map g.op.toLoc).toFunctor.map (𝟙 _) := by
  rw [← pullHom_eq_pullHom_iff _ _ g u' u' hu' hu',
    pullHom_restrict hP hom q y y hy hy u u hu hu g q' y' y' u' u' hq' hy' hy' hu' hu', h,
    pullHom_id_self]

/-- The cocycle law holds after restriction along `g` as soon as the pullback functor of `g`
identifies its two sides. -/
lemma restrict_comp_of_map_eq ⦃Y : C⦄ (q : Y ⟶ S) ⦃a b c : ι⦄ (y₁ : Y ⟶ X a) (y₂ : Y ⟶ X b)
    (y₃ : Y ⟶ X c) (hy₁ : y₁ ≫ f a = q) (hy₂ : y₂ ≫ f b = q) (hy₃ : y₃ ≫ f c = q)
    (u₁ : Y ⟶ X₀ a) (u₂ : Y ⟶ X₀ b) (u₃ : Y ⟶ X₀ c) (hu₁ : y₁ ≫ t a = u₁)
    (hu₂ : y₂ ≫ t b = u₂) (hu₃ : y₃ ≫ t c = u₃) ⦃Y' : C⦄ (g : Y' ⟶ Y) (q' : Y' ⟶ S)
    (y₁' : Y' ⟶ X a) (y₂' : Y' ⟶ X b) (y₃' : Y' ⟶ X c) (u₁' : Y' ⟶ X₀ a) (u₂' : Y' ⟶ X₀ b)
    (u₃' : Y' ⟶ X₀ c) (hq' : g ≫ q = q') (hy₁' : g ≫ y₁ = y₁') (hy₂' : g ≫ y₂ = y₂')
    (hy₃' : g ≫ y₃ = y₃') (hu₁' : g ≫ u₁ = u₁') (hu₂' : g ≫ u₂ = u₂') (hu₃' : g ≫ u₃ = u₃')
    (h : (F.map g.op.toLoc).toFunctor.map (restrict hP hom q y₁ y₂ hy₁ hy₂ u₁ u₂ hu₁ hu₂ ≫
        restrict hP hom q y₂ y₃ hy₂ hy₃ u₂ u₃ hu₂ hu₃) =
      (F.map g.op.toLoc).toFunctor.map (restrict hP hom q y₁ y₃ hy₁ hy₃ u₁ u₃ hu₁ hu₃)) :
    restrict hP hom q' y₁' y₂' (by rw [← hy₁', ← hq', Category.assoc, hy₁])
        (by rw [← hy₂', ← hq', Category.assoc, hy₂]) u₁' u₂'
        (by rw [← hy₁', ← hu₁', Category.assoc, hu₁])
        (by rw [← hy₂', ← hu₂', Category.assoc, hu₂]) ≫
      restrict hP hom q' y₂' y₃' (by rw [← hy₂', ← hq', Category.assoc, hy₂])
        (by rw [← hy₃', ← hq', Category.assoc, hy₃]) u₂' u₃'
        (by rw [← hy₂', ← hu₂', Category.assoc, hu₂])
        (by rw [← hy₃', ← hu₃', Category.assoc, hu₃]) =
      restrict hP hom q' y₁' y₃' (by rw [← hy₁', ← hq', Category.assoc, hy₁])
        (by rw [← hy₃', ← hq', Category.assoc, hy₃]) u₁' u₃'
        (by rw [← hy₁', ← hu₁', Category.assoc, hu₁])
        (by rw [← hy₃', ← hu₃', Category.assoc, hu₃]) := by
  rw [← pullHom_restrict hP hom q y₁ y₂ hy₁ hy₂ u₁ u₂ hu₁ hu₂ g q' y₁' y₂' u₁' u₂' hq' hy₁' hy₂'
      hu₁' hu₂',
    ← pullHom_restrict hP hom q y₂ y₃ hy₂ hy₃ u₂ u₃ hu₂ hu₃ g q' y₂' y₃' u₂' u₃' hq' hy₂' hy₃'
      hu₂' hu₃',
    ← pullHom_restrict hP hom q y₁ y₃ hy₁ hy₃ u₁ u₃ hu₁ hu₃ g q' y₁' y₃' u₁' u₃' hq' hy₁' hy₃'
      hu₁' hu₃',
    ← pullHom_comp, (pullHom_eq_pullHom_iff _ _ g u₁' u₃' hu₁' hu₃').2 h]

/-- The pullback functor of `g` identifies the two sides of the cocycle law if that law holds
after restriction along `g`. -/
lemma map_restrict_comp_eq ⦃Y : C⦄ (q : Y ⟶ S) ⦃a b c : ι⦄ (y₁ : Y ⟶ X a) (y₂ : Y ⟶ X b)
    (y₃ : Y ⟶ X c) (hy₁ : y₁ ≫ f a = q) (hy₂ : y₂ ≫ f b = q) (hy₃ : y₃ ≫ f c = q)
    (u₁ : Y ⟶ X₀ a) (u₂ : Y ⟶ X₀ b) (u₃ : Y ⟶ X₀ c) (hu₁ : y₁ ≫ t a = u₁)
    (hu₂ : y₂ ≫ t b = u₂) (hu₃ : y₃ ≫ t c = u₃) ⦃Y' : C⦄ (g : Y' ⟶ Y) (q' : Y' ⟶ S)
    (y₁' : Y' ⟶ X a) (y₂' : Y' ⟶ X b) (y₃' : Y' ⟶ X c) (u₁' : Y' ⟶ X₀ a) (u₂' : Y' ⟶ X₀ b)
    (u₃' : Y' ⟶ X₀ c) (hq' : g ≫ q = q') (hy₁' : g ≫ y₁ = y₁') (hy₂' : g ≫ y₂ = y₂')
    (hy₃' : g ≫ y₃ = y₃') (hu₁' : g ≫ u₁ = u₁') (hu₂' : g ≫ u₂ = u₂') (hu₃' : g ≫ u₃ = u₃')
    (h : restrict hP hom q' y₁' y₂' (by rw [← hy₁', ← hq', Category.assoc, hy₁])
        (by rw [← hy₂', ← hq', Category.assoc, hy₂]) u₁' u₂'
        (by rw [← hy₁', ← hu₁', Category.assoc, hu₁])
        (by rw [← hy₂', ← hu₂', Category.assoc, hu₂]) ≫
      restrict hP hom q' y₂' y₃' (by rw [← hy₂', ← hq', Category.assoc, hy₂])
        (by rw [← hy₃', ← hq', Category.assoc, hy₃]) u₂' u₃'
        (by rw [← hy₂', ← hu₂', Category.assoc, hu₂])
        (by rw [← hy₃', ← hu₃', Category.assoc, hu₃]) =
      restrict hP hom q' y₁' y₃' (by rw [← hy₁', ← hq', Category.assoc, hy₁])
        (by rw [← hy₃', ← hq', Category.assoc, hy₃]) u₁' u₃'
        (by rw [← hy₁', ← hu₁', Category.assoc, hu₁])
        (by rw [← hy₃', ← hu₃', Category.assoc, hu₃])) :
    (F.map g.op.toLoc).toFunctor.map (restrict hP hom q y₁ y₂ hy₁ hy₂ u₁ u₂ hu₁ hu₂ ≫
        restrict hP hom q y₂ y₃ hy₂ hy₃ u₂ u₃ hu₂ hu₃) =
      (F.map g.op.toLoc).toFunctor.map (restrict hP hom q y₁ y₃ hy₁ hy₃ u₁ u₃ hu₁ hu₃) := by
  rw [← pullHom_eq_pullHom_iff _ _ g u₁' u₃' hu₁' hu₃',
    pullHom_comp _ _ g u₁' u₂' u₃' hu₁' hu₂' hu₃',
    pullHom_restrict hP hom q y₁ y₂ hy₁ hy₂ u₁ u₂ hu₁ hu₂ g q' y₁' y₂' u₁' u₂' hq' hy₁' hy₂'
      hu₁' hu₂',
    pullHom_restrict hP hom q y₂ y₃ hy₂ hy₃ u₂ u₃ hu₂ hu₃ g q' y₂' y₃' u₂' u₃' hq' hy₂' hy₃'
      hu₂' hu₃',
    pullHom_restrict hP hom q y₁ y₃ hy₁ hy₃ u₁ u₃ hu₁ hu₃ g q' y₁' y₃' u₁' u₃' hq' hy₁' hy₃'
      hu₁' hu₃', h]

section Pull

variable {S' : C} {p : S' ⟶ S} {X' : ι → C} {f' : ∀ a, X' a ⟶ S'} {p' : ∀ a, X' a ⟶ X a}
  (w : ∀ a, p' a ≫ f a = f' a ≫ p)

/-- A family of transition morphisms on the pullbacks `P a b` satisfies the laws of a descent
datum after base change along `p : S' ⟶ S`: the identity and cocycle laws hold on every object
over `S'`, for the maps to the `X a` factoring through `p' a : X' a ⟶ X a`. -/
structure IsCocycleOver : Prop where
  self ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a : ι⦄ (g : Y ⟶ X' a) (hg : g ≫ f' a = q') (q : Y ⟶ S)
    (y : Y ⟶ X a) (u : Y ⟶ X₀ a) (hq : q' ≫ p = q) (hy : g ≫ p' a = y) (hu : y ≫ t a = u) :
    restrict hP hom q y y (by rw [← hy, ← hq, Category.assoc, w, reassoc_of% hg])
      (by rw [← hy, ← hq, Category.assoc, w, reassoc_of% hg]) u u hu hu = 𝟙 _
  comp ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b c : ι⦄ (g₁ : Y ⟶ X' a) (g₂ : Y ⟶ X' b) (g₃ : Y ⟶ X' c)
    (hg₁ : g₁ ≫ f' a = q') (hg₂ : g₂ ≫ f' b = q') (hg₃ : g₃ ≫ f' c = q') (q : Y ⟶ S)
    (y₁ : Y ⟶ X a) (y₂ : Y ⟶ X b) (y₃ : Y ⟶ X c) (u₁ : Y ⟶ X₀ a) (u₂ : Y ⟶ X₀ b)
    (u₃ : Y ⟶ X₀ c) (hq : q' ≫ p = q) (hy₁ : g₁ ≫ p' a = y₁) (hy₂ : g₂ ≫ p' b = y₂)
    (hy₃ : g₃ ≫ p' c = y₃) (hu₁ : y₁ ≫ t a = u₁) (hu₂ : y₂ ≫ t b = u₂) (hu₃ : y₃ ≫ t c = u₃) :
    restrict hP hom q y₁ y₂ (by rw [← hy₁, ← hq, Category.assoc, w, reassoc_of% hg₁])
        (by rw [← hy₂, ← hq, Category.assoc, w, reassoc_of% hg₂]) u₁ u₂ hu₁ hu₂ ≫
      restrict hP hom q y₂ y₃ (by rw [← hy₂, ← hq, Category.assoc, w, reassoc_of% hg₂])
        (by rw [← hy₃, ← hq, Category.assoc, w, reassoc_of% hg₃]) u₂ u₃ hu₂ hu₃ =
      restrict hP hom q y₁ y₃ (by rw [← hy₁, ← hq, Category.assoc, w, reassoc_of% hg₁])
        (by rw [← hy₃, ← hq, Category.assoc, w, reassoc_of% hg₃]) u₁ u₃ hu₁ hu₃

variable {t' : ∀ a, X' a ⟶ X₀ a} (ht' : ∀ a, p' a ≫ t a = t' a)

/-- The transition morphisms of the base change along `p` of a family of transition morphisms
on the pullbacks `P a b`. -/
noncomputable def baseChangeHom ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b : ι⦄ (g₁ : Y ⟶ X' a)
    (g₂ : Y ⟶ X' b) (hg₁ : g₁ ≫ f' a = q') (hg₂ : g₂ ≫ f' b = q') :
    (F.map g₁.op.toLoc).toFunctor.obj ((F.map (t' a).op.toLoc).toFunctor.obj (obj a)) ⟶
      (F.map g₂.op.toLoc).toFunctor.obj ((F.map (t' b).op.toLoc).toFunctor.obj (obj b)) :=
  (F.mapComp' (t' a).op.toLoc g₁.op.toLoc (g₁ ≫ t' a).op.toLoc
    (by rw [op_comp, Quiver.Hom.comp_toLoc])).inv.toNatTrans.app _ ≫
    restrict hP hom (q' ≫ p) (g₁ ≫ p' a) (g₂ ≫ p' b) (by rw [Category.assoc, w, reassoc_of% hg₁])
      (by rw [Category.assoc, w, reassoc_of% hg₂]) (g₁ ≫ t' a) (g₂ ≫ t' b)
      (by rw [Category.assoc, ht']) (by rw [Category.assoc, ht']) ≫
    (F.mapComp' (t' b).op.toLoc g₂.op.toLoc (g₂ ≫ t' b).op.toLoc
      (by rw [op_comp, Quiver.Hom.comp_toLoc])).hom.toNatTrans.app _

@[reassoc]
lemma baseChangeHom_eq ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b : ι⦄ (g₁ : Y ⟶ X' a) (g₂ : Y ⟶ X' b)
    (hg₁ : g₁ ≫ f' a = q') (hg₂ : g₂ ≫ f' b = q') (q : Y ⟶ S) (y₁ : Y ⟶ X a) (y₂ : Y ⟶ X b)
    (u₁ : Y ⟶ X₀ a) (u₂ : Y ⟶ X₀ b) (hq : q' ≫ p = q) (hy₁ : g₁ ≫ p' a = y₁)
    (hy₂ : g₂ ≫ p' b = y₂) (hu₁ : g₁ ≫ t' a = u₁) (hu₂ : g₂ ≫ t' b = u₂) :
    baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂ =
      (F.mapComp' (t' a).op.toLoc g₁.op.toLoc u₁.op.toLoc
        (by rw [← hu₁, op_comp, Quiver.Hom.comp_toLoc])).inv.toNatTrans.app _ ≫
      restrict hP hom q y₁ y₂ (by rw [← hq, ← hy₁, Category.assoc, w, reassoc_of% hg₁])
        (by rw [← hq, ← hy₂, Category.assoc, w, reassoc_of% hg₂]) u₁ u₂
        (by rw [← hy₁, ← hu₁, Category.assoc, ht']) (by rw [← hy₂, ← hu₂, Category.assoc, ht']) ≫
      (F.mapComp' (t' b).op.toLoc g₂.op.toLoc u₂.op.toLoc
        (by rw [← hu₂, op_comp, Quiver.Hom.comp_toLoc])).hom.toNatTrans.app _ := by
  subst hq hy₁ hy₂ hu₁ hu₂
  rfl

/-- The restriction of transition morphisms to an object over `S'`, through their base change
along `p`. -/
lemma restrict_eq_baseChangeHom ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b : ι⦄ (g₁ : Y ⟶ X' a)
    (g₂ : Y ⟶ X' b) (hg₁ : g₁ ≫ f' a = q') (hg₂ : g₂ ≫ f' b = q') (q : Y ⟶ S) (y₁ : Y ⟶ X a)
    (y₂ : Y ⟶ X b) (u₁ : Y ⟶ X₀ a) (u₂ : Y ⟶ X₀ b) (hq : q' ≫ p = q) (hy₁ : g₁ ≫ p' a = y₁)
    (hy₂ : g₂ ≫ p' b = y₂) (hu₁ : g₁ ≫ t' a = u₁) (hu₂ : g₂ ≫ t' b = u₂) :
    restrict hP hom q y₁ y₂ (by rw [← hq, ← hy₁, Category.assoc, w, reassoc_of% hg₁])
        (by rw [← hq, ← hy₂, Category.assoc, w, reassoc_of% hg₂]) u₁ u₂
        (by rw [← hy₁, ← hu₁, Category.assoc, ht']) (by rw [← hy₂, ← hu₂, Category.assoc, ht']) =
      (F.mapComp' (t' a).op.toLoc g₁.op.toLoc u₁.op.toLoc
        (by rw [← hu₁, op_comp, Quiver.Hom.comp_toLoc])).hom.toNatTrans.app _ ≫
      baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂ ≫
      (F.mapComp' (t' b).op.toLoc g₂.op.toLoc u₂.op.toLoc
        (by rw [← hu₂, op_comp, Quiver.Hom.comp_toLoc])).inv.toNatTrans.app _ := by
  rw [baseChangeHom_eq hP hom w ht' q' g₁ g₂ hg₁ hg₂ q y₁ y₂ u₁ u₂ hq hy₁ hy₂ hu₁ hu₂]
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app,
    Cat.Hom.hom_inv_id_toNatTrans_app_assoc, Category.comp_id]

/-- Base-changed transition morphisms are compatible with restriction. -/
lemma pullHom_baseChangeHom ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b : ι⦄ (g₁ : Y ⟶ X' a) (g₂ : Y ⟶ X' b)
    (hg₁ : g₁ ≫ f' a = q') (hg₂ : g₂ ≫ f' b = q') ⦃Y' : C⦄ (γ : Y' ⟶ Y) (q'' : Y' ⟶ S')
    (g₁' : Y' ⟶ X' a) (g₂' : Y' ⟶ X' b) (hq'' : γ ≫ q' = q'') (hg₁' : γ ≫ g₁ = g₁')
    (hg₂' : γ ≫ g₂ = g₂') :
    pullHom (baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂) γ g₁' g₂' hg₁' hg₂' =
      baseChangeHom hP hom w ht' q'' g₁' g₂' (by rw [← hg₁', ← hq'', Category.assoc, hg₁])
        (by rw [← hg₂', ← hq'', Category.assoc, hg₂]) := by
  rw [baseChangeHom_eq hP hom w ht' q'' g₁' g₂' _ _ (q'' ≫ p) (g₁' ≫ p' a) (g₂' ≫ p' b)
      (g₁' ≫ t' a) (g₂' ≫ t' b) rfl rfl rfl rfl rfl,
    baseChangeHom_eq hP hom w ht' q' g₁ g₂ hg₁ hg₂ (q' ≫ p) (g₁ ≫ p' a) (g₂ ≫ p' b)
      (g₁ ≫ t' a) (g₂ ≫ t' b) rfl rfl rfl rfl rfl,
    pullHom_comp _ _ γ g₁' (g₁' ≫ t' a) g₂' hg₁' (by rw [← hg₁', Category.assoc]) hg₂',
    pullHom_comp _ _ γ (g₁' ≫ t' a) (g₂' ≫ t' b) g₂' (by rw [← hg₁', Category.assoc])
      (by rw [← hg₂', Category.assoc]) hg₂',
    pullHom_mapComp'_inv, pullHom_mapComp'_hom,
    pullHom_restrict hP hom (q' ≫ p) (g₁ ≫ p' a) (g₂ ≫ p' b) _ _ (g₁ ≫ t' a) (g₂ ≫ t' b) _ _ γ
      (q'' ≫ p) (g₁' ≫ p' a) (g₂' ≫ p' b) (g₁' ≫ t' a) (g₂' ≫ t' b)
      (by rw [reassoc_of% hq'']) (by rw [reassoc_of% hg₁']) (by rw [reassoc_of% hg₂'])
      (by rw [reassoc_of% hg₁']) (by rw [reassoc_of% hg₂'])]
  all_goals rfl

variable {hP hom w}

/-- The base change along `p : S' ⟶ S` of a family of transition morphisms on the pullbacks
`P a b` which satisfies the laws of a descent datum after this base change. -/
@[expose]
noncomputable def IsCocycleOver.descentData (h : IsCocycleOver hP hom w)
    (ht' : ∀ a, p' a ≫ t a = t' a) : F.DescentData f' where
  obj a := (F.map (t' a).op.toLoc).toFunctor.obj (obj a)
  hom _ q' _ _ g₁ g₂ hg₁ hg₂ := baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂
  pullHom_hom _ _ γ q' q'' hq'' _ _ g₁ g₂ hg₁ hg₂ g₁' g₂' hg₁' hg₂' :=
    pullHom_baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂ γ q'' g₁' g₂' hq'' hg₁' hg₂'
  hom_self Y q' a g hg := by
    rw [baseChangeHom_eq hP hom w ht' q' g g hg hg (q' ≫ p) (g ≫ p' a) (g ≫ p' a) (g ≫ t' a)
      (g ≫ t' a) rfl rfl rfl rfl rfl, h.self q' g hg _ _ _ rfl rfl (by rw [Category.assoc, ht'])]
    simp
  hom_comp Y q' a b c g₁ g₂ g₃ hg₁ hg₂ hg₃ := by
    rw [baseChangeHom_eq hP hom w ht' q' g₁ g₂ hg₁ hg₂ (q' ≫ p) (g₁ ≫ p' a) (g₂ ≫ p' b)
        (g₁ ≫ t' a) (g₂ ≫ t' b) rfl rfl rfl rfl rfl,
      baseChangeHom_eq hP hom w ht' q' g₂ g₃ hg₂ hg₃ (q' ≫ p) (g₂ ≫ p' b) (g₃ ≫ p' c)
        (g₂ ≫ t' b) (g₃ ≫ t' c) rfl rfl rfl rfl rfl,
      baseChangeHom_eq hP hom w ht' q' g₁ g₃ hg₁ hg₃ (q' ≫ p) (g₁ ≫ p' a) (g₃ ≫ p' c)
        (g₁ ≫ t' a) (g₃ ≫ t' c) rfl rfl rfl rfl rfl,
      ← h.comp q' g₁ g₂ g₃ hg₁ hg₂ hg₃ _ _ _ _ _ _ _ rfl rfl rfl rfl
        (by rw [Category.assoc, ht']) (by rw [Category.assoc, ht']) (by rw [Category.assoc, ht'])]
    simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]

@[simp]
lemma IsCocycleOver.descentData_obj (h : IsCocycleOver hP hom w) (ht' : ∀ a, p' a ≫ t a = t' a)
    (a : ι) : (h.descentData ht').obj a = (F.map (t' a).op.toLoc).toFunctor.obj (obj a) := by
  rfl

@[simp]
lemma IsCocycleOver.descentData_hom (h : IsCocycleOver hP hom w) (ht' : ∀ a, p' a ≫ t a = t' a)
    ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b : ι⦄ (g₁ : Y ⟶ X' a) (g₂ : Y ⟶ X' b) (hg₁ : g₁ ≫ f' a = q')
    (hg₂ : g₂ ≫ f' b = q') :
    (h.descentData ht').hom q' g₁ g₂ hg₁ hg₂ = baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂ := by
  rfl

variable (hP hom w) in
/-- If the base-changed transition morphisms are intertwined with the transition morphisms of
a descent datum by isomorphisms of the objects, then they satisfy the laws of a descent
datum. -/
lemma isCocycleOver_of_iso (D : F.DescentData f')
    (e : ∀ a, D.obj a ≅ (F.map (t' a).op.toLoc).toFunctor.obj (obj a))
    (he : ∀ ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b : ι⦄ (g₁ : Y ⟶ X' a) (g₂ : Y ⟶ X' b)
      (hg₁ : g₁ ≫ f' a = q') (hg₂ : g₂ ≫ f' b = q'),
      (F.map g₁.op.toLoc).toFunctor.map (e a).hom ≫ baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂ =
        D.hom q' g₁ g₂ hg₁ hg₂ ≫ (F.map g₂.op.toLoc).toFunctor.map (e b).hom) :
    IsCocycleOver hP hom w := by
  have he' ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b : ι⦄ (g₁ : Y ⟶ X' a) (g₂ : Y ⟶ X' b)
      (hg₁ : g₁ ≫ f' a = q') (hg₂ : g₂ ≫ f' b = q') :
      baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂ =
        (F.map g₁.op.toLoc).toFunctor.map (e a).inv ≫
          D.hom q' g₁ g₂ hg₁ hg₂ ≫ (F.map g₂.op.toLoc).toFunctor.map (e b).hom := by
    rw [← he q' g₁ g₂ hg₁ hg₂, Iso.inv_hom_id_map_assoc]
  refine ⟨fun Y q' a g hg q y u hq hy hu ↦ ?_,
    fun Y q' a b c g₁ g₂ g₃ hg₁ hg₂ hg₃ q y₁ y₂ y₃ u₁ u₂ u₃ hq hy₁ hy₂ hy₃ hu₁ hu₂ hu₃ ↦ ?_⟩
  · have hu' : g ≫ t' a = u := by rw [← hu, ← hy, Category.assoc, ht']
    rw [restrict_eq_baseChangeHom hP hom w ht' q' g g hg hg q y y u u hq hy hy hu' hu',
      he' q' g g hg hg, D.hom_self q' g hg]
    simp
  · have hu₁' : g₁ ≫ t' a = u₁ := by rw [← hu₁, ← hy₁, Category.assoc, ht']
    have hu₂' : g₂ ≫ t' b = u₂ := by rw [← hu₂, ← hy₂, Category.assoc, ht']
    have hu₃' : g₃ ≫ t' c = u₃ := by rw [← hu₃, ← hy₃, Category.assoc, ht']
    rw [restrict_eq_baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂ q y₁ y₂ u₁ u₂ hq hy₁ hy₂ hu₁'
        hu₂',
      restrict_eq_baseChangeHom hP hom w ht' q' g₂ g₃ hg₂ hg₃ q y₂ y₃ u₂ u₃ hq hy₂ hy₃ hu₂' hu₃',
      restrict_eq_baseChangeHom hP hom w ht' q' g₁ g₃ hg₁ hg₃ q y₁ y₃ u₁ u₃ hq hy₁ hy₃ hu₁' hu₃',
      he' q' g₁ g₂ hg₁ hg₂, he' q' g₂ g₃ hg₂ hg₃, he' q' g₁ g₃ hg₁ hg₃,
      ← D.hom_comp q' g₁ g₂ g₃ hg₁ hg₂ hg₃]
    simp only [Category.assoc, Iso.hom_inv_id_map_assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]

/-- A descent datum whose transition morphisms are intertwined with base-changed transition
morphisms is isomorphic to the descent datum these define. -/
noncomputable def IsCocycleOver.descentDataIso (h : IsCocycleOver hP hom w)
    (D : F.DescentData f') (e : ∀ a, D.obj a ≅ (F.map (t' a).op.toLoc).toFunctor.obj (obj a))
    (he : ∀ ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b : ι⦄ (g₁ : Y ⟶ X' a) (g₂ : Y ⟶ X' b)
      (hg₁ : g₁ ≫ f' a = q') (hg₂ : g₂ ≫ f' b = q'),
      (F.map g₁.op.toLoc).toFunctor.map (e a).hom ≫ baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂ =
        D.hom q' g₁ g₂ hg₁ hg₂ ≫ (F.map g₂.op.toLoc).toFunctor.map (e b).hom) :
    D ≅ h.descentData ht' :=
  DescentData.isoMk e fun _ q' _ _ g₁ g₂ hg₁ hg₂ ↦ he q' g₁ g₂ hg₁ hg₂

end Pull

section Transfer

variable {S' : C} {p : S' ⟶ S} {X' : ι → C} {f' : ∀ a, X' a ⟶ S'} {p' : ∀ a, X' a ⟶ X a}
  {w : ∀ a, p' a ≫ f a = f' a ≫ p} {hP hom}

/-- If the laws of a descent datum hold after base change along `p`, the pullback functor of
`p' a` identifies the self-transition on `X a` with the identity. -/
lemma IsCocycleOver.map_restrict_self_eq (h : IsCocycleOver hP hom w) (a : ι) :
    (F.map (p' a).op.toLoc).toFunctor.map (restrict hP hom (f a) (𝟙 _) (𝟙 _)
        (Category.id_comp _) (Category.id_comp _) (t a) (t a) (Category.id_comp _)
        (Category.id_comp _)) =
      (F.map (p' a).op.toLoc).toFunctor.map (𝟙 _) :=
  PreDescentData.map_restrict_self_eq hP hom (f a) (𝟙 _) _ (t a) _ (p' a) (p' a ≫ f a) (p' a)
    (p' a ≫ t a) rfl (Category.comp_id _) rfl
    (h.self (f' a) (𝟙 _) (Category.id_comp _) (p' a ≫ f a) (p' a) (p' a ≫ t a) (w a).symm
      (Category.id_comp _) rfl)

/-- If the laws of a descent datum hold after base change along `p`, the pullback functor of a
morphism `ψ : Z' ⟶ Z` over `p` identifies the two sides of the cocycle law on `Z`. -/
lemma IsCocycleOver.map_restrict_comp_eq (h : IsCocycleOver hP hom w) ⦃Z : C⦄ (qZ : Z ⟶ S)
    ⦃a b c : ι⦄ (z₁ : Z ⟶ X a) (z₂ : Z ⟶ X b) (z₃ : Z ⟶ X c) (hz₁ : z₁ ≫ f a = qZ)
    (hz₂ : z₂ ≫ f b = qZ) (hz₃ : z₃ ≫ f c = qZ) (v₁ : Z ⟶ X₀ a) (v₂ : Z ⟶ X₀ b)
    (v₃ : Z ⟶ X₀ c) (hv₁ : z₁ ≫ t a = v₁) (hv₂ : z₂ ≫ t b = v₂) (hv₃ : z₃ ≫ t c = v₃)
    ⦃Z' : C⦄ (ψ : Z' ⟶ Z) (q' : Z' ⟶ S') (g₁ : Z' ⟶ X' a) (g₂ : Z' ⟶ X' b) (g₃ : Z' ⟶ X' c)
    (hg₁ : g₁ ≫ f' a = q') (hg₂ : g₂ ≫ f' b = q') (hg₃ : g₃ ≫ f' c = q')
    (hψ₁ : g₁ ≫ p' a = ψ ≫ z₁) (hψ₂ : g₂ ≫ p' b = ψ ≫ z₂) (hψ₃ : g₃ ≫ p' c = ψ ≫ z₃) :
    (F.map ψ.op.toLoc).toFunctor.map (restrict hP hom qZ z₁ z₂ hz₁ hz₂ v₁ v₂ hv₁ hv₂ ≫
        restrict hP hom qZ z₂ z₃ hz₂ hz₃ v₂ v₃ hv₂ hv₃) =
      (F.map ψ.op.toLoc).toFunctor.map (restrict hP hom qZ z₁ z₃ hz₁ hz₃ v₁ v₃ hv₁ hv₃) :=
  PreDescentData.map_restrict_comp_eq hP hom qZ z₁ z₂ z₃ hz₁ hz₂ hz₃ v₁ v₂ v₃ hv₁ hv₂ hv₃ ψ
    (ψ ≫ qZ) (ψ ≫ z₁) (ψ ≫ z₂) (ψ ≫ z₃) (ψ ≫ v₁) (ψ ≫ v₂) (ψ ≫ v₃) rfl rfl rfl rfl rfl rfl rfl
    (h.comp q' g₁ g₂ g₃ hg₁ hg₂ hg₃ (ψ ≫ qZ) (ψ ≫ z₁) (ψ ≫ z₂) (ψ ≫ z₃) (ψ ≫ v₁) (ψ ≫ v₂)
      (ψ ≫ v₃) (by rw [← hg₁, Category.assoc, ← w, reassoc_of% hψ₁, hz₁]) hψ₁ hψ₂ hψ₃
      (by rw [Category.assoc, hv₁]) (by rw [Category.assoc, hv₂]) (by rw [Category.assoc, hv₃]))

variable (hP hom w) in
/-- The laws of a descent datum hold after base change along `p` as soon as the pullback
functors of the `p' a` identify the self-transitions with identities, and those of suitable
morphisms `ψ a b c : Z' a b c ⟶ Z a b c` over `p` identify the two sides of the cocycle law,
where every triple of maps to the `X' a` over `S'` factors through `Z' a b c`. -/
lemma isCocycleOver_of_map_eq
    (hself : ∀ a, (F.map (p' a).op.toLoc).toFunctor.map (restrict hP hom (f a) (𝟙 _) (𝟙 _)
        (Category.id_comp _) (Category.id_comp _) (t a) (t a) (Category.id_comp _)
        (Category.id_comp _)) =
      (F.map (p' a).op.toLoc).toFunctor.map (𝟙 _))
    {Z : ι → ι → ι → C} (qZ : ∀ a b c, Z a b c ⟶ S) (z₁ : ∀ a b c, Z a b c ⟶ X a)
    (z₂ : ∀ a b c, Z a b c ⟶ X b) (z₃ : ∀ a b c, Z a b c ⟶ X c)
    (hz₁ : ∀ a b c, z₁ a b c ≫ f a = qZ a b c) (hz₂ : ∀ a b c, z₂ a b c ≫ f b = qZ a b c)
    (hz₃ : ∀ a b c, z₃ a b c ≫ f c = qZ a b c) {Z' : ι → ι → ι → C}
    (ψ : ∀ a b c, Z' a b c ⟶ Z a b c) (g₁ : ∀ a b c, Z' a b c ⟶ X' a)
    (g₂ : ∀ a b c, Z' a b c ⟶ X' b) (g₃ : ∀ a b c, Z' a b c ⟶ X' c)
    (hg₁ : ∀ a b c, g₁ a b c ≫ p' a = ψ a b c ≫ z₁ a b c)
    (hg₂ : ∀ a b c, g₂ a b c ≫ p' b = ψ a b c ≫ z₂ a b c)
    (hg₃ : ∀ a b c, g₃ a b c ≫ p' c = ψ a b c ≫ z₃ a b c)
    (hlift : ∀ ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b c : ι⦄ (y₁ : Y ⟶ X' a) (y₂ : Y ⟶ X' b)
      (y₃ : Y ⟶ X' c), y₁ ≫ f' a = q' → y₂ ≫ f' b = q' → y₃ ≫ f' c = q' →
      ∃ φ : Y ⟶ Z' a b c, φ ≫ g₁ a b c = y₁ ∧ φ ≫ g₂ a b c = y₂ ∧ φ ≫ g₃ a b c = y₃)
    (hcomp : ∀ a b c, (F.map (ψ a b c).op.toLoc).toFunctor.map
        (restrict hP hom (qZ a b c) (z₁ a b c) (z₂ a b c) (hz₁ a b c) (hz₂ a b c)
            (z₁ a b c ≫ t a) (z₂ a b c ≫ t b) rfl rfl ≫
          restrict hP hom (qZ a b c) (z₂ a b c) (z₃ a b c) (hz₂ a b c) (hz₃ a b c)
            (z₂ a b c ≫ t b) (z₃ a b c ≫ t c) rfl rfl) =
      (F.map (ψ a b c).op.toLoc).toFunctor.map
        (restrict hP hom (qZ a b c) (z₁ a b c) (z₃ a b c) (hz₁ a b c) (hz₃ a b c)
          (z₁ a b c ≫ t a) (z₃ a b c ≫ t c) rfl rfl)) :
    IsCocycleOver hP hom w := by
  refine ⟨fun Y q' a g hg q y u hq hy hu ↦ ?_,
    fun Y q' a b c y₁' y₂' y₃' hy₁' hy₂' hy₃' q y₁ y₂ y₃ u₁ u₂ u₃ hq hy₁ hy₂ hy₃ hu₁ hu₂ hu₃ ↦ ?_⟩
  · have h₁ := restrict_self_of_map_eq hP hom (f a) (𝟙 _) (Category.id_comp _) (t a)
      (Category.id_comp _) (p' a) (p' a ≫ f a) (p' a) (p' a ≫ t a) rfl (Category.comp_id _) rfl
      (hself a)
    exact restrict_self_of_map_eq hP hom (p' a ≫ f a) (p' a) rfl (p' a ≫ t a) rfl g q y u
      (by rw [← hq, ← hg, Category.assoc, w]) hy (by rw [← hu, ← hy, Category.assoc])
      (congrArg _ h₁)
  · obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ := hlift q' y₁' y₂' y₃' hy₁' hy₂' hy₃'
    have h₁ := restrict_comp_of_map_eq hP hom (qZ a b c) (z₁ a b c) (z₂ a b c) (z₃ a b c)
      (hz₁ a b c) (hz₂ a b c) (hz₃ a b c) _ _ _ rfl rfl rfl (ψ a b c) (ψ a b c ≫ qZ a b c)
      (ψ a b c ≫ z₁ a b c) (ψ a b c ≫ z₂ a b c) (ψ a b c ≫ z₃ a b c)
      (ψ a b c ≫ z₁ a b c ≫ t a) (ψ a b c ≫ z₂ a b c ≫ t b) (ψ a b c ≫ z₃ a b c ≫ t c)
      rfl rfl rfl rfl rfl rfl rfl (hcomp a b c)
    have e₁ : φ ≫ ψ a b c ≫ z₁ a b c = y₁ := by rw [← hg₁, reassoc_of% hφ₁, hy₁]
    have e₂ : φ ≫ ψ a b c ≫ z₂ a b c = y₂ := by rw [← hg₂, reassoc_of% hφ₂, hy₂]
    have e₃ : φ ≫ ψ a b c ≫ z₃ a b c = y₃ := by rw [← hg₃, reassoc_of% hφ₃, hy₃]
    exact restrict_comp_of_map_eq hP hom _ _ _ _ _ _ _ _ _ _ _ _ _ φ q y₁ y₂ y₃ u₁ u₂ u₃
      (by rw [← hq, ← hy₁', ← hφ₁, Category.assoc, Category.assoc, ← w, reassoc_of% hg₁, hz₁])
      e₁ e₂ e₃ (by rw [← hu₁, ← e₁, Category.assoc, Category.assoc])
      (by rw [← hu₂, ← e₂, Category.assoc, Category.assoc])
      (by rw [← hu₃, ← e₃, Category.assoc, Category.assoc]) (congrArg _ h₁)

end Transfer

section Pullback

variable {S' : C} {p : S' ⟶ S} {X' : ι → C} {f' : ∀ a, X' a ⟶ S'} {p' : ∀ a, X' a ⟶ X a}
  (w : ∀ a, p' a ≫ f a = f' a ≫ p) {t' : ∀ a, X' a ⟶ X₀ a} (ht' : ∀ a, p' a ≫ t a = t' a)

/-- Isomorphisms of objects intertwine the transition morphisms of a descent datum with
base-changed transition morphisms as soon as they do so on pullbacks of the covering family. -/
lemma baseChangeHom_comm_of_isPullback (D : F.DescentData f')
    (e : ∀ a, D.obj a ≅ (F.map (t' a).op.toLoc).toFunctor.obj (obj a)) {P' : ι → ι → C}
    {p₁' : ∀ a b, P' a b ⟶ X' a} {p₂' : ∀ a b, P' a b ⟶ X' b}
    (hP' : ∀ a b, IsPullback (p₁' a b) (p₂' a b) (f' a) (f' b))
    (he : ∀ a b, (F.map (p₁' a b).op.toLoc).toFunctor.map (e a).hom ≫
        baseChangeHom hP hom w ht' (p₁' a b ≫ f' a) (p₁' a b) (p₂' a b) rfl (hP' a b).w.symm =
      D.hom (p₁' a b ≫ f' a) (p₁' a b) (p₂' a b) rfl (hP' a b).w.symm ≫
        (F.map (p₂' a b).op.toLoc).toFunctor.map (e b).hom)
    ⦃Y : C⦄ (q' : Y ⟶ S') ⦃a b : ι⦄ (g₁ : Y ⟶ X' a) (g₂ : Y ⟶ X' b) (hg₁ : g₁ ≫ f' a = q')
    (hg₂ : g₂ ≫ f' b = q') :
    (F.map g₁.op.toLoc).toFunctor.map (e a).hom ≫ baseChangeHom hP hom w ht' q' g₁ g₂ hg₁ hg₂ =
      D.hom q' g₁ g₂ hg₁ hg₂ ≫ (F.map g₂.op.toLoc).toFunctor.map (e b).hom := by
  let γ := (hP' a b).lift g₁ g₂ (hg₁.trans hg₂.symm)
  have hγ₁ : γ ≫ p₁' a b = g₁ := (hP' a b).lift_fst _ _ _
  have hγ₂ : γ ≫ p₂' a b = g₂ := (hP' a b).lift_snd _ _ _
  have hq : γ ≫ p₁' a b ≫ f' a = q' := by rw [reassoc_of% hγ₁, hg₁]
  rw [← D.pullHom_hom γ _ q' hq _ _ rfl (hP' a b).w.symm _ _ hγ₁ hγ₂,
    ← pullHom_baseChangeHom hP hom w ht' _ (p₁' a b) (p₂' a b) rfl (hP' a b).w.symm γ q' g₁ g₂
      hq hγ₁ hγ₂]
  dsimp only [pullHom]
  rw [mapComp'_hom_naturality_assoc, ← Functor.map_comp_assoc, he, Functor.map_comp_assoc,
    mapComp'_inv_naturality]
  simp only [Category.assoc]

end Pullback

section Comp

/-- Conjugating a morphism by two commutative squares of isomorphisms. -/
private lemma comp_conj_aux {D : Type*} [Category D] {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : D}
    (m₁ : a₁ ⟶ b₁) (R₁ : c₁ ≅ b₁) (Q₁ : d₁ ≅ a₁) (T₁ : c₁ ≅ d₁) (m₂ : a₂ ⟶ b₂) (R₂ : c₂ ≅ b₂)
    (Q₂ : d₂ ≅ a₂) (T₂ : c₂ ≅ d₂) (P : c₁ ⟶ c₂) (h₁ : m₁ ≫ R₁.inv = Q₁.inv ≫ T₁.inv)
    (h₂ : m₂ ≫ R₂.inv = Q₂.inv ≫ T₂.inv) :
    m₁ ≫ R₁.inv ≫ P ≫ R₂.hom = (Q₁.inv ≫ (T₁.inv ≫ P ≫ T₂.hom) ≫ Q₂.hom) ≫ m₂ := by
  have h₂' : R₂.hom = T₂.hom ≫ Q₂.hom ≫ m₂ := by
    rw [← cancel_mono R₂.inv, Iso.hom_inv_id, Category.assoc, Category.assoc, h₂,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  rw [reassoc_of% h₁, h₂']
  simp only [Category.assoc]

variable {S' : C} {p : S' ⟶ S} {X' : ι → C} {f' : ∀ a, X' a ⟶ S'} {p' : ∀ a, X' a ⟶ X a}
  {w : ∀ a, p' a ≫ f a = f' a ≫ p} {t' : ∀ a, X' a ⟶ X₀ a} {hP hom}
  {S'' : C} {q : S'' ⟶ S'} {X'' : ι → C} {f'' : ∀ a, X'' a ⟶ S''}
  {q' : ∀ a, X'' a ⟶ X' a} (w' : ∀ a, q' a ≫ f' a = f'' a ≫ q) {r : S'' ⟶ S}
  {r' : ∀ a, X'' a ⟶ X a} {wr : ∀ a, r' a ≫ f a = f'' a ≫ r} {t'' : ∀ a, X'' a ⟶ X₀ a}

/-- The compatibility of base change of transition morphisms with composition, on transition
morphisms. -/
private lemma IsCocycleOver.pullFunctorObjIso_comm (h : IsCocycleOver hP hom w)
    (ht' : ∀ a, p' a ≫ t a = t' a) (ht'' : ∀ a, r' a ≫ t a = t'' a) (hqr : q ≫ p = r)
    (hqr' : ∀ a, q' a ≫ p' a = r' a) (hqt : ∀ a, q' a ≫ t' a = t'' a) ⦃Y : C⦄ (s : Y ⟶ S'')
    ⦃a b : ι⦄ (g₁ : Y ⟶ X'' a) (g₂ : Y ⟶ X'' b) (hg₁ : g₁ ≫ f'' a = s) (hg₂ : g₂ ≫ f'' b = s) :
    (F.map g₁.op.toLoc).toFunctor.map
        ((F.compIso (t' a).op (q' a).op (t'' a).op (by rw [← op_comp, hqt]) (obj a)).inv) ≫
      baseChangeHom hP hom wr ht'' s g₁ g₂ hg₁ hg₂ =
    ((DescentData.pullFunctor F (α := fun a ↦ a) w').obj (h.descentData ht')).hom s g₁ g₂ hg₁
        hg₂ ≫
      (F.map g₂.op.toLoc).toFunctor.map
        ((F.compIso (t' b).op (q' b).op (t'' b).op (by rw [← op_comp, hqt]) (obj b)).inv) := by
  have e₁ : (g₁ ≫ q' a) ≫ t' a = g₁ ≫ t'' a := by rw [Category.assoc, hqt]
  have e₂ : (g₂ ≫ q' b) ≫ t' b = g₂ ≫ t'' b := by rw [Category.assoc, hqt]
  have hL : ((DescentData.pullFunctor F (α := fun a ↦ a) w').obj (h.descentData ht')).hom s g₁ g₂
      hg₁ hg₂ =
      (F.compIso (q' a).op g₁.op (g₁ ≫ q' a).op (by rw [op_comp]) _).inv ≫
        ((F.compIso (t' a).op (g₁ ≫ q' a).op (g₁ ≫ t'' a).op (by rw [← op_comp, e₁]) _).inv ≫
          restrict hP hom (s ≫ r) (g₁ ≫ r' a) (g₂ ≫ r' b)
            (by rw [Category.assoc, wr, reassoc_of% hg₁])
            (by rw [Category.assoc, wr, reassoc_of% hg₂]) (g₁ ≫ t'' a) (g₂ ≫ t'' b)
            (by rw [Category.assoc, ht'']) (by rw [Category.assoc, ht'']) ≫
          (F.compIso (t' b).op (g₂ ≫ q' b).op (g₂ ≫ t'' b).op (by rw [← op_comp, e₂]) _).hom) ≫
        (F.compIso (q' b).op g₂.op (g₂ ≫ q' b).op (by rw [op_comp]) _).hom := by
    rw [DescentData.pullFunctor_obj_hom_eq w' (h.descentData ht') s g₁ g₂ (s ≫ q) (g₁ ≫ q' a)
      (g₂ ≫ q' b) hg₁ hg₂ rfl rfl rfl, IsCocycleOver.descentData_hom,
      baseChangeHom_eq hP hom w ht' (s ≫ q) (g₁ ≫ q' a) (g₂ ≫ q' b)
        (by rw [Category.assoc, w', reassoc_of% hg₁])
        (by rw [Category.assoc, w', reassoc_of% hg₂]) (s ≫ r) (g₁ ≫ r' a) (g₂ ≫ r' b)
        (g₁ ≫ t'' a) (g₂ ≫ t'' b) (by rw [Category.assoc, hqr]) (by rw [Category.assoc, hqr'])
        (by rw [Category.assoc, hqr']) e₁ e₂]
    rfl
  rw [hL, baseChangeHom_eq hP hom wr ht'' s g₁ g₂ hg₁ hg₂ (s ≫ r) (g₁ ≫ r' a) (g₂ ≫ r' b)
    (g₁ ≫ t'' a) (g₂ ≫ t'' b) rfl rfl rfl rfl rfl]
  refine comp_conj_aux _ (F.compIso (t'' a).op g₁.op (g₁ ≫ t'' a).op (by rw [op_comp]) _)
    (F.compIso (q' a).op g₁.op (g₁ ≫ q' a).op (by rw [op_comp]) _)
    (F.compIso (t' a).op (g₁ ≫ q' a).op (g₁ ≫ t'' a).op (by rw [← op_comp, e₁]) _) _
    (F.compIso (t'' b).op g₂.op (g₂ ≫ t'' b).op (by rw [op_comp]) _)
    (F.compIso (q' b).op g₂.op (g₂ ≫ q' b).op (by rw [op_comp]) _)
    (F.compIso (t' b).op (g₂ ≫ q' b).op (g₂ ≫ t'' b).op (by rw [← op_comp, e₂]) _) _ ?_ ?_
  · exact F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app (t' a).op.toLoc (q' a).op.toLoc
      g₁.op.toLoc (t'' a).op.toLoc (g₁ ≫ q' a).op.toLoc (g₁ ≫ t'' a).op.toLoc
      (by rw [← hqt, op_comp, Quiver.Hom.comp_toLoc]) (by rw [op_comp, Quiver.Hom.comp_toLoc])
      (by rw [op_comp, Quiver.Hom.comp_toLoc]) (obj a)
  · exact F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app (t' b).op.toLoc (q' b).op.toLoc
      g₂.op.toLoc (t'' b).op.toLoc (g₂ ≫ q' b).op.toLoc (g₂ ≫ t'' b).op.toLoc
      (by rw [← hqt, op_comp, Quiver.Hom.comp_toLoc]) (by rw [op_comp, Quiver.Hom.comp_toLoc])
      (by rw [op_comp, Quiver.Hom.comp_toLoc]) (obj b)

/-- Base change of transition morphisms is compatible with composition: pulling back the
descent datum over `S'` to `S''` gives the descent datum over `S''`. -/
noncomputable def IsCocycleOver.pullFunctorObjIso (h : IsCocycleOver hP hom w)
    (hr : IsCocycleOver hP hom wr) (ht' : ∀ a, p' a ≫ t a = t' a)
    (ht'' : ∀ a, r' a ≫ t a = t'' a) (hqr : q ≫ p = r) (hqr' : ∀ a, q' a ≫ p' a = r' a) :
    (DescentData.pullFunctor F (α := fun a ↦ a) w').obj (h.descentData ht') ≅
      hr.descentData ht'' :=
  have hqt (a : ι) : q' a ≫ t' a = t'' a := by rw [← ht', ← ht'', ← hqr', Category.assoc]
  DescentData.isoMk
    (fun a ↦ (F.compIso (t' a).op (q' a).op (t'' a).op (by rw [← op_comp, hqt]) (obj a)).symm)
    fun _ s _ _ g₁ g₂ hg₁ hg₂ ↦
      h.pullFunctorObjIso_comm (wr := wr) w' ht' ht'' hqr hqr' hqt s g₁ g₂ hg₁ hg₂

end Comp

end PreDescentData

end CategoryTheory.Pseudofunctor
