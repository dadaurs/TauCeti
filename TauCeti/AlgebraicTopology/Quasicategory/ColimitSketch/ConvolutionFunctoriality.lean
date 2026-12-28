/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Convolution

/-!
# Functoriality of convolution products

Let `C` be a category with finite products, and let `m : C ⟶ A` be a functor which is universal
among the functors to members of a class `Q` of quasicategories which take certain cones in the
opposite of `C` to colimit cocones. The products in `C` extend along `m` to functors `A ^ S ⟶ A`
which preserve small colimits in each variable. Let `L : A ⟶ A'` be a functor which preserves small
colimits, and suppose that the products in `C` also extend along `m ≫ L` to such functors on `A'`.
We show that `L` is compatible with the products: `L (⨂ i, a i) ≃ ⨂ i, L (a i)`, naturally in the
objects `a i`.

This follows from the universal property in several variables: both sides are functors `A ^ S ⟶ A'`
which preserve small colimits in each variable, and they agree on the image of `m`.

## Main results

* `SSet.ColimitSketch.IsRestrictionEquivalence.equivalentFunctors`: continuous functors are
  equivalent if their restrictions along a restriction equivalence are.
* `SSet.ColimitSketch.isContinuous_piObjMap`: products of colimit preserving functors.
* `SSet.ColimitSketch.IsUniversal.equivalentFunctors_tensor`: compatibility with products.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.2.1.9 and §4.8.1.
-/

public section

universe w' w u

open CategoryTheory MonoidalClosed Opposite Simplicial TauCeti

namespace SSet.ColimitSketch

open QCat

variable {ι : Type w'} {K : ι → SSet.{u}}

/-- **Uniqueness.** Continuous functors are equivalent if their restrictions along a restriction
equivalence are equivalent. -/
theorem IsRestrictionEquivalence.equivalentFunctors {X Y : ColimitSketch K}
    {k : X.carrier ⟶ Y.carrier} {D : SSet.{u}} [D.Quasicategory]
    (h : IsRestrictionEquivalence X Y k D) {F G : Y.carrier ⟶ D} (hF : Y.IsContinuous F)
    (hG : Y.IsContinuous G) (e : EquivalentFunctors (k ≫ F) (k ≫ G)) : EquivalentFunctors F G := by
  obtain ⟨hk, hk'⟩ := h
  obtain ⟨v, hv⟩ := exists_functors_vertex F hF
  obtain ⟨w, hw⟩ := exists_functors_vertex G hG
  obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 e
  have : (mapHomotopyCategory (restrictFunctors k hk (D := D))).IsEquivalence :=
    hk'.isEquivalence_mapHomotopyCategory
  obtain ⟨i⟩ := (nonempty_iso_mk_functors_iff _ _).2
    ⟨α.ofEq (restrictFunctors_app_val hk hv).symm (restrictFunctors_app_val hk hw).symm,
      (Edge.isEquivalence_ofEq_iff _ _).2 hα⟩
  obtain ⟨a, ha⟩ := (nonempty_iso_mk_functors_iff v w).1
    ⟨(mapHomotopyCategory (restrictFunctors k hk)).preimageIso i⟩
  exact EquivalentFunctors.iff_exists_edge.2 ⟨a.ofEq hv hw, (Edge.isEquivalence_ofEq_iff _ _).2 ha⟩

/-- Products of functors which preserve colimits take cocones which are colimit cocones in one
variable and constant in the others to such cocones. -/
lemma isContinuous_piObjMap {J : Type} {A B : J → SSet.{u}} {L : ∀ j, A j ⟶ B j}
    (hL : ∀ j, PreservesColimitsOfShapes K (L j)) {D : SSet.{u}} {f : piObj B ⟶ D}
    (hf : (pi fun j ↦ ofSSet K (B j)).IsContinuous f) :
    (pi fun j ↦ ofSSet K (A j)).IsContinuous (piObj.map L ≫ f) := by
  rintro i φ ⟨j, hj, hj'⟩
  have h := hf i (φ ≫ piObj.map L) ⟨j, hL j i _ hj, fun j' h ↦ ?_⟩
  · exact (congrArg IsColimitCocone (Category.assoc φ (piObj.map L) f)).mp h
  · obtain ⟨x, hx⟩ := hj' j' h
    exact ⟨(L j').app _ x, (congrArg (· ≫ L j') hx).trans (const_comp _ _)⟩

/-- **Compatibility with products.** Let `m` be a universal functor from `C` to `A` and let
`L : A ⟶ A'` be a functor which preserves small colimits. If functors `T` on `A` and `T'` on `A'`
extend the products of `C` along `m` and `m ≫ L`, and preserve small colimits in each variable, then
there is a natural equivalence `L (T a) ≃ T' (L ∘ a)`. -/
theorem IsUniversal.equivalentFunctors_tensor {C : Type (w + 1)} [Category.{w} C]
    [Limits.HasFiniteProducts C] {W : ConeClass (nerve Cᵒᵖ)} {Q : ObjectProperty QCat.{w + 1}}
    {A A' : SSet.{w + 1}} {m : (nerve Cᵒᵖ).op ⟶ A} [A'.Quasicategory]
    (hm : IsUniversal (X := ofCones.{w} W) Q m) (hA' : Q ⟨A', inferInstance⟩)
    (hQ : ∀ ⦃D D' : QCat.{w + 1}⦄ (f : D ⟶ D'), QCat.IsCategoricalEquivalence f → (Q D ↔ Q D'))
    (hQ' : ∀ D, Q D → HasColimitsOfShapes smallShape.{w, w + 1} D.obj)
    (hX : ∀ D, Q D → Q ⟨(ofCones.{w} W).functors D.obj, inferInstance⟩)
    {L : A ⟶ A'} (hL : PreservesColimitsOfShapes smallShape.{w, w + 1} L)
    {S : Type} [Finite S] {T : (piObj fun _ : S ↦ A) ⟶ A} {T' : (piObj fun _ : S ↦ A') ⟶ A'}
    (hT : (ColimitSketch.pi fun _ : S ↦ .ofSSet smallShape.{w, w + 1} A).IsContinuous T)
    (hT' : (ColimitSketch.pi fun _ : S ↦ .ofSSet smallShape.{w, w + 1} A').IsContinuous T')
    (e : EquivalentFunctors (piObj.map (fun _ : S ↦ m) ≫ T) (nerveProductOp C S ≫ m))
    (e' : EquivalentFunctors (piObj.map (fun _ : S ↦ m ≫ L) ≫ T')
      (nerveProductOp C S ≫ m ≫ L)) :
    EquivalentFunctors (T ≫ L) (piObj.map (fun _ : S ↦ L) ≫ T') := by
  have h := (IsRestrictionEquivalence.pi hQ hQ' (J := S) (fun _ ↦ hX)
    (fun _ _ hD ↦ hm.isRestrictionEquivalence hD) hA').2
  refine h.equivalentFunctors (hT.comp hL) (isContinuous_piObjMap (fun _ ↦ hL) hT') ?_
  exact (e.comp_right L).trans e'.symm

end SSet.ColimitSketch
