/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Accessible
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingPresheaf

/-!
# Classes of local objects for small sets of maps

Let `C` be a quasicategory. We say that a class `P` of objects of `C` is a *small local class* if
there is a small set `W` of maps of `C` such that `P` is the class of `W`-local objects. When `C` is
presentable, the full subcategory of `C` spanned by a small local class is presentable, and its
inclusion is accessible and has a left adjoint.

Small local classes are closed under small intersections and under inverse images along right
adjoint functors. For the latter, let `F ⊣ G` be an adjunction. By the equivalences
`Map(F x, d) ≃ Map(x, G d)`, the object `G d` is `W`-local exactly when `d` is local for the images
of the maps in `W` under `F`.

## Main definitions and results

* `SSet.IsSmallLocalClass P`: `P` is the class of local objects for a small set of maps.
* `SSet.IsSmallLocalClass.forall`: small intersections.
* `SSet.IsSmallLocalClass.comap`: inverse images along right adjoints.
* `SSet.IsSmallLocalClass.isPresentable`, `SSet.IsSmallLocalClass.isAccessibleFunctor_ι` and
  `SSet.IsSmallLocalClass.exists_adjunction`: the full subcategory spanned by a small local class.

## References

* J. Lurie, *Higher Topos Theory*, Section 5.5.4.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open QCat

/-- A class `P` of objects of a quasicategory is a *small local class* if it is the class of local
objects for a small set of maps. -/
def IsSmallLocalClass {C : SSet.{u}} [C.Quasicategory] (P : C _⦋0⦌ → Prop) : Prop :=
  ∃ W : Set (C _⦋1⦌), Small.{w} W ∧ ∀ x, IsLocalObject W x ↔ P x

lemma isSmallLocalClass_iff {C : SSet.{u}} [C.Quasicategory] {P : C _⦋0⦌ → Prop} :
    IsSmallLocalClass.{w} P ↔
      ∃ W : Set (C _⦋1⦌), Small.{w} W ∧ ∀ x, IsLocalObject W x ↔ P x := Iff.rfl

namespace IsSmallLocalClass

section

variable {C : SSet.{u}} [C.Quasicategory]

/-- The class of local objects for a small set of maps is a small local class. -/
lemma isLocalObject (W : Set (C _⦋1⦌)) [Small.{w} W] : IsSmallLocalClass.{w} (IsLocalObject W) :=
  ⟨W, inferInstance, fun _ ↦ Iff.rfl⟩

/-- **Intersections.** The intersection of a small family of small local classes is a small local
class. -/
protected lemma «forall» {ι : Type*} [Small.{w} ι] {P : ι → C _⦋0⦌ → Prop}
    (hP : ∀ i, IsSmallLocalClass.{w} (P i)) : IsSmallLocalClass.{w} fun x ↦ ∀ i, P i x := by
  choose W hW h using hP
  refine ⟨⋃ i, W i, small_iUnion _, fun x ↦ ⟨fun hx i ↦ (h i x).1 (hx.mono ?_), fun hx ↦ ?_⟩⟩
  · exact Set.subset_iUnion W i
  · intro a b e he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 he
    exact (h i x).2 (hx i) e hi

/-- The intersection of two small local classes is a small local class. -/
protected lemma and {P Q : C _⦋0⦌ → Prop} (hP : IsSmallLocalClass.{w} P)
    (hQ : IsSmallLocalClass.{w} Q) : IsSmallLocalClass.{w} fun x ↦ P x ∧ Q x := by
  simpa [Bool.forall_bool] using
    IsSmallLocalClass.forall.{w} (P := fun b : Bool ↦ if b then Q else P) fun b ↦ by
      cases b <;> simpa

end

/-- **Inverse images along right adjoints.** Let `F ⊣ G` be an adjunction of quasicategories and let
`P` be a small local class of the target of `G`. Then the objects `d` with `G d` in `P` form a small
local class. -/
theorem comap {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
    {P : C.obj _⦋0⦌ → Prop} (hP : IsSmallLocalClass.{w} P) :
    IsSmallLocalClass.{w} fun d ↦ P (G.hom.app _ d) := by
  obtain ⟨W, _, h⟩ := hP
  refine ⟨F.hom.app _ '' W, small_image _ _, fun d ↦ ?_⟩
  refine Iff.trans ?_ (h _)
  refine ⟨fun hd x y e he ↦ ?_, fun hd a b e he ↦ ?_⟩
  · exact (adj.isWeakHomotopyEquivalence_precomp_iff e d).2
      (hd (e.map F.hom) ⟨_, he, (e.map_edge F.hom).symm⟩)
  · obtain ⟨s, hs, hse⟩ := he
    obtain ⟨a, b, e', rfl⟩ : ∃ (a b : C.obj _⦋0⦌) (e' : Edge a b), e'.edge = s :=
      ⟨_, _, Edge.mk' s, rfl⟩
    have h' : (e'.map F.hom).edge = e.edge := (e'.map_edge F.hom).trans hse
    obtain rfl := (e'.map F.hom).src_eq.symm.trans ((congrArg _ h').trans e.src_eq)
    obtain rfl := (e'.map F.hom).tgt_eq.symm.trans ((congrArg _ h').trans e.tgt_eq)
    obtain rfl : e'.map F.hom = e := Edge.ext h'
    exact (adj.isWeakHomotopyEquivalence_precomp_iff e' d).1 (hd e' hs)

section

variable {C : QCat.{max w u}} [IsPresentable.{w, u} C.obj] {P : C.obj _⦋0⦌ → Prop}

/-- The full subcategory of a presentable quasicategory spanned by a small local class is
presentable. -/
theorem isPresentable (hP : IsSmallLocalClass.{w} P) :
    IsPresentable.{w, u} (C.obj.fullEnhancedSubcategory P : SSet) := by
  obtain ⟨W, _, h⟩ := hP
  obtain rfl : IsLocalObject W = P := funext fun x ↦ propext (h x)
  exact IsPresentable.isPresentable_localObjects.{w, u} W

/-- The inclusion of the full subcategory spanned by a small local class of a presentable
quasicategory is accessible. -/
theorem isAccessibleFunctor_ι (hP : IsSmallLocalClass.{w} P) :
    IsAccessibleFunctor.{w} (C.obj.fullEnhancedSubcategory P).ι := by
  obtain ⟨W, _, h⟩ := hP
  obtain rfl : IsLocalObject W = P := funext fun x ↦ propext (h x)
  exact IsPresentable.isAccessibleFunctor_localObjects_ι.{w, u} W

/-- The inclusion of the full subcategory of a presentable quasicategory `C` spanned by a small
local class has a left adjoint, which is the identity on the subcategory. -/
theorem exists_adjunction (hP : IsSmallLocalClass.{w} P) :
    ∃ (F : C ⟶ ⟨C.obj.fullEnhancedSubcategory P, inferInstance⟩)
      (_ : Bicategory.Adjunction F (ObjectProperty.homMk (C.obj.fullEnhancedSubcategory P).ι)),
      (C.obj.fullEnhancedSubcategory P).ι ≫ F.hom = 𝟙 _ := by
  obtain ⟨W, _, h⟩ := hP
  obtain rfl : IsLocalObject W = P := funext fun x ↦ propext (h x)
  exact IsPresentable.exists_adjunction_localIncl.{w, u} W

end

end IsSmallLocalClass

end SSet
