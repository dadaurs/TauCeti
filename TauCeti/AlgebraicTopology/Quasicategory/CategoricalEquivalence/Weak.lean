/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Opposite
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.LoopFunctor
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctorsOp
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Categorical equivalences of simplicial sets

A map `k : K ⟶ A` of simplicial sets is a *categorical equivalence* if restriction along `k` is an
equivalence `Fun(A, D) ⟶ Fun(K, D)` for all quasicategories `D`. For quasicategories `K` and `A`
this is implied by the existence of an inverse up to equivalence. We show that categorical
equivalences are closed under composition, products with a fixed simplicial set and opposites, and
that inner anodyne extensions are categorical equivalences.

## Main definitions

* `SSet.IsWeakCategoricalEquivalence k`.

## Main results

* `SSet.QCat.IsCategoricalEquivalence.op`: opposites of categorical equivalences of quasicategories.
* `SSet.IsWeakCategoricalEquivalence.whiskerLeft`, `SSet.IsWeakCategoricalEquivalence.whiskerRight`
  and `SSet.IsWeakCategoricalEquivalence.op`.

## References

* J. Lurie, *Higher Topos Theory*, Section 2.2.5.
* A. Joyal, *The theory of quasi-categories and its applications*, 2008.
-/

public section

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed MorphismProperty Opposite Simplicial

namespace SSet

namespace QCat

/-- A functor with an inverse up to equivalence of functors is a categorical equivalence. -/
lemma isCategoricalEquivalence_of_equivalentFunctors {X Y : QCat.{u}} {f : X ⟶ Y}
    (g : Y.obj ⟶ X.obj) (h : EquivalentFunctors (f.hom ≫ g) (𝟙 _))
    (h' : EquivalentFunctors (g ≫ f.hom) (𝟙 _)) : IsCategoricalEquivalence f := by
  obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 h
  obtain ⟨β, hβ⟩ := EquivalentFunctors.iff_exists_edge.1 h'
  exact isCategoricalEquivalence_of_isEquivalence_comp (ObjectProperty.homMk g) (α := α) hα
    (β := β) hβ

/-- The opposite of a categorical equivalence is a categorical equivalence. -/
theorem IsCategoricalEquivalence.op {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) : IsCatEquiv (opFunctor.map f.hom) := by
  obtain ⟨g, hg, hg'⟩ := hf.exists_equivalentFunctors
  refine isCategoricalEquivalence_of_equivalentFunctors (opFunctor.map g) ?_ ?_
  · have := hg.op
    rwa [Functor.map_comp, CategoryTheory.Functor.map_id] at this
  · have := hg'.op
    rwa [Functor.map_comp, CategoryTheory.Functor.map_id] at this

end QCat

variable {K L A B D : SSet.{u}}

/-- In a commutative square whose vertical maps are isomorphisms, one horizontal map is a
categorical equivalence if and only if the other is. -/
lemma isCatEquiv_iff_of_comm_iso {X Y X' Y' : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    [X'.Quasicategory] [Y'.Quasicategory] (a : X ≅ X') (b : Y ≅ Y') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : f ≫ b.hom = a.hom ≫ f') : IsCatEquiv f ↔ IsCatEquiv f' :=
  QCat.IsCategoricalEquivalence.iff_of_comm_iso (X := ⟨X, inferInstance⟩)
    (Y := ⟨Y, inferInstance⟩) (X' := ⟨X', inferInstance⟩) (Y' := ⟨Y', inferInstance⟩) a b h

/-- A map of simplicial sets is a (weak) categorical equivalence if restriction along it is an
equivalence of quasicategories of functors to all quasicategories (HTT, Proposition 2.2.5.8). -/
@[expose]
def IsWeakCategoricalEquivalence (k : K ⟶ A) : Prop :=
  ∀ (D : SSet.{u}) [D.Quasicategory], IsCatEquiv ((pre k).app D)

/-- An equivalence of quasicategories is a weak categorical equivalence. -/
lemma QCat.IsCategoricalEquivalence.isWeakCategoricalEquivalence {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) : IsWeakCategoricalEquivalence f.hom :=
  fun D _ ↦ hf.pre_app D

/-- Inner anodyne extensions are categorical equivalences. -/
lemma isWeakCategoricalEquivalence_of_innerAnodyneExtensions {k : K ⟶ A}
    (hk : innerAnodyneExtensions k) : IsWeakCategoricalEquivalence k :=
  fun D _ ↦ .of_rlp (innerAnodyneExtensions.rlp_monomorphisms_pre_app hk D)

namespace IsWeakCategoricalEquivalence

lemma of_isIso (k : K ⟶ A) [IsIso k] : IsWeakCategoricalEquivalence k := fun D _ ↦ by
  have : IsIso ((pre k).app D) := ⟨(pre (inv k)).app D, by
    rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id, NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id, NatTrans.id_app]⟩
  exact .of_rlp (rlp_of_isIso _ _)

lemma comp {k : K ⟶ A} {l : A ⟶ B} (hk : IsWeakCategoricalEquivalence k)
    (hl : IsWeakCategoricalEquivalence l) : IsWeakCategoricalEquivalence (k ≫ l) := fun D _ ↦ by
  rw [pre_map, NatTrans.comp_app]
  exact (hl D).comp (hk D)

/-- Products with a fixed simplicial set preserve categorical equivalences. -/
theorem whiskerLeft {k : K ⟶ A} (hk : IsWeakCategoricalEquivalence k) (L : SSet.{u}) :
    IsWeakCategoricalEquivalence (L ◁ k) := fun D _ ↦
  (isCatEquiv_iff_of_comm_iso (ihomCurryIso L A D) (ihomCurryIso L K D)
    (pre_whiskerLeft_app_comp_ihomCurryIso_hom D k)).2 (hk _)

/-- Products with a fixed simplicial set preserve categorical equivalences. -/
theorem whiskerRight {k : K ⟶ A} (hk : IsWeakCategoricalEquivalence k) (L : SSet.{u}) :
    IsWeakCategoricalEquivalence (k ▷ L) := by
  have h : k ▷ L = (β_ K L).hom ≫ L ◁ k ≫ (β_ L A).hom := by simp
  rw [h]
  exact (of_isIso _).comp ((hk.whiskerLeft L).comp (of_isIso _))

/-- The opposite of a categorical equivalence is a categorical equivalence. -/
theorem op {k : K ⟶ A} (hk : IsWeakCategoricalEquivalence k) :
    IsWeakCategoricalEquivalence (opFunctor.map k) := fun D _ ↦ by
  have h : IsCatEquiv (opFunctor.map ((pre (opFunctor.map k)).app D)) := by
    exact (isCatEquiv_iff_of_comm_iso (ihomOpTransposeIso A D) (ihomOpTransposeIso K D)
      (opFunctor_map_pre_app_comp_ihomOpTransposeIso_hom k)).2 (hk D.op)
  exact (isCatEquiv_iff_of_comm_iso (X := ((ihom A.op).obj D).op.op)
    (Y := ((ihom K.op).obj D).op.op) (X' := (ihom A.op).obj D) (Y' := (ihom K.op).obj D)
    (opFunctorCompOpFunctorIso.app ((ihom A.op).obj D))
    (opFunctorCompOpFunctorIso.app ((ihom K.op).obj D))
    (opFunctorCompOpFunctorIso.hom.naturality _)).1
      (QCat.IsCategoricalEquivalence.op h)

end IsWeakCategoricalEquivalence

end SSet
