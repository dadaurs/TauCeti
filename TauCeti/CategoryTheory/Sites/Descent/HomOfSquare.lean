/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Square

/-!
# Morphisms of descent data along a square, from their component over the monomorphic leg

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a prestack for a Grothendieck topology `J`, let
`j : Z ⟶ Y` be a monomorphism and `f : X ⟶ Y` a morphism, with `E = X ×_Y Z` and projections
`a : E ⟶ X` and `b : E ⟶ Z`, and assume that `X ×_Y X` is covered by the arrows which equalise
the two projections or lie over `Z`, as for an abstract blowup square. Let `D` and `D'` be descent
data for the pair `{f, j}`.

A morphism `D ⟶ D'` is a pair of morphisms between the objects over `X` and over `Z` which are
compatible with the transitions over `E`
(`CategoryTheory.Pseudofunctor.DescentData.comm_of_isPullback_of_square`). As the transition of
`D'` over `E` is an isomorphism, inverting it turns the compatibility into a formula for the
pullback to `E` of the component `s` over `X`: it has to be the composite of the transition of
`D`, the pullback of the component `τ` over `Z` and the inverse transition of `D'`. This file
records that form of the compatibility. It is the one to use when `s` is constructed by extending
a prescribed morphism from `E` to `X`.

## Main results

* `CategoryTheory.Pseudofunctor.DescentData.exists_hom_of_isPullback_of_square`: a morphism over
  `X` and an isomorphism over `Z` satisfying that formula are the components of a morphism of
  descent data along the square.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 2, for gluing along abstract blowup squares.
-/

public section

open CategoryTheory Limits Opposite

universe u v u' v'

namespace CategoryTheory.Pseudofunctor.DescentData

open WalkingPair

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

variable {X Y Z E P : C} {f : X ⟶ Y} {j : Z ⟶ Y} {a : E ⟶ X} {b : E ⟶ Z}
  (H : IsPullback a b f j) [Mono j] {p₁ p₂ : P ⟶ X} (hP : IsPullback p₁ p₂ f f)
  {J : GrothendieckTopology C} [F.IsPrestack J]
  (hR : Sieve.eqOrFactorsThru p₁ p₂ (p₁ ≫ f) j ∈ J P)

include H hP hR in
/-- **Morphisms of descent data along a square with invertible component over `Z`.** Let `D` and
`D'` be descent data for `{f, j}`, `τ` an isomorphism between their objects over `Z`, and `s` a
morphism between their objects over `X`. If the pullback of `s` to `E = X ×_Y Z` is the composite
of the transition of `D`, the pullback of `τ` and the inverse transition of `D'`, then `s` and
`τ` are the components of a morphism of descent data. -/
theorem exists_hom_of_isPullback_of_square {D D' : F.DescentData (pairArrows f j)}
    (s : D.obj left ⟶ D'.obj left) (τ : D.obj right ≅ D'.obj right)
    (h : (F.map a.op.toLoc).toFunctor.map s =
      (D.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≪≫
        (F.map b.op.toLoc).toFunctor.mapIso τ ≪≫
        (D'.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm).symm).hom) :
    ∃ θ : D ⟶ D', θ.hom left = s ∧ θ.hom right = τ.hom :=
  ⟨⟨fun k ↦ WalkingPair.casesOn k s τ.hom, comm_of_isPullback_of_square H hP hR _
    ((Iso.eq_comp_inv (D'.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm)).1
      (h.trans (Category.assoc _ _ _).symm))⟩, rfl, rfl⟩

end CategoryTheory.Pseudofunctor.DescentData
