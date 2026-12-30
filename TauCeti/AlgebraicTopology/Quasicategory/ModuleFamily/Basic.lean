/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily
public import TauCeti.CategoryTheory.Category.Pointed.FinSmash
public import TauCeti.CategoryTheory.Category.Pointed.Marked
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Families of modules in a symmetric monoidal quasicategory

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. A commutative algebra in the fibre
over `⟨m⟩` is a functor `N(Fin_*) ⟶ X` over `n ↦ n ∧ m` which sends inert maps to coCartesian edges.
A module over a varying algebra is a functor on the category `MarkedFinPointed` of finite pointed
sets with a marked point. We define such families for an arbitrary category `A` over
`MarkedFinPointed`: the simplicial set `SSet.moduleFamily q J` over `N(Fin_*)` consists of the
functors `N(A) ⟶ X` over `a ↦ J a ∧ m` which send the morphisms with inert image to coCartesian
edges.

## Main definitions

* `SSet.smashNerve`: the smash product on the nerve of `Fin_*`.
* `SSet.moduleShape J`: the map `(a, m) ↦ J a ∧ m`.
* `SSet.inertEdges J`: the morphisms of `A` with inert image.
* `SSet.moduleFamily q J`: the family of functors.
* `SSet.moduleFamily.restr`: the restriction along a functor of shapes.

## References

* J. Lurie, *Higher Algebra*, §3.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti

namespace SSet

/-- The smash product of finite pointed sets, on nerves. -/
@[expose]
def smashNerve : nerve FinPointed.{u} ⊗ nerve FinPointed.{u} ⟶ nerve FinPointed.{u} where
  app _ := ↾fun p ↦ p.1.prod' p.2 ⋙ FinPointed.smash

variable {A A' A'' : Type u} [Category.{u} A] [Category.{u} A'] [Category.{u} A'']

/-- The map `(a, m) ↦ J a ∧ m` for a functor `J` to the finite pointed sets with a marked point. -/
@[expose]
def moduleShape (J : A ⥤ MarkedFinPointed.{u}) :
    nerve A ⊗ nerve FinPointed.{u} ⟶ nerve FinPointed.{u} :=
  nerveMap (J ⋙ MarkedFinPointed.forget) ▷ _ ≫ smashNerve

lemma moduleShape_comp (F : A' ⥤ A) (J : A ⥤ MarkedFinPointed.{u}) :
    moduleShape (F ⋙ J) = nerveMap F ▷ _ ≫ moduleShape J := rfl

/-- The morphisms with inert image in the finite pointed sets. -/
@[expose]
def inertEdges (J : A ⥤ MarkedFinPointed.{u}) : Set ((nerve A) _⦋1⦌) :=
  {e | (J.map (ComposableArrows.hom e)).hom.IsInert}

lemma mem_inertEdges_iff {J : A ⥤ MarkedFinPointed.{u}} {e : (nerve A) _⦋1⦌} :
    e ∈ inertEdges J ↔ (J.map (ComposableArrows.hom e)).hom.IsInert := Iff.rfl

lemma nerveMap_mem_inertEdges_iff {F : A' ⥤ A} {J : A ⥤ MarkedFinPointed.{u}}
    {e : (nerve A') _⦋1⦌} :
    (nerveMap F).app _ e ∈ inertEdges J ↔ e ∈ inertEdges (F ⋙ J) := Iff.rfl

instance mono_nerveMap_linear : Mono (nerveMap MarkedFinPointed.linear.{u}) :=
  Functor.mono_nerveMap _ MarkedFinPointed.linear_obj_injective

instance mono_nerveMap_nullShape : Mono (nerveMap MarkedFinPointed.nullShape.{u}) :=
  Functor.mono_nerveMap _ MarkedFinPointed.nullShape_obj_injective

instance mono_nerveMap_nullShape_linear :
    Mono (nerveMap (MarkedFinPointed.nullShape.{u} ⋙ MarkedFinPointed.linear)) :=
  Functor.mono_nerveMap _
    (MarkedFinPointed.linear_obj_injective.comp MarkedFinPointed.nullShape_obj_injective)

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The family of functors `N(A) ⟶ X` over `a ↦ J a ∧ m` which send morphisms with inert image to
coCartesian edges. -/
noncomputable abbrev moduleFamily (J : A ⥤ MarkedFinPointed.{u}) : SSet.{u} :=
  markedFamily q (moduleShape J) (inertEdges J)

namespace moduleFamily

/-- The projection to the parameters. -/
noncomputable abbrev π (J : A ⥤ MarkedFinPointed.{u}) :
    moduleFamily q J ⟶ nerve FinPointed.{u} :=
  markedFamily.ι q (moduleShape J) (inertEdges J) ≫ ihomFamily.π q (moduleShape J)

/-- The restriction along a functor of shapes. -/
noncomputable abbrev restr (F : A' ⥤ A) (J : A ⥤ MarkedFinPointed.{u}) :
    moduleFamily q J ⟶ moduleFamily q (F ⋙ J) :=
  markedFamily.restr q (nerveMap F) (moduleShape_comp F J) fun _ h ↦ h

end moduleFamily

end SSet
