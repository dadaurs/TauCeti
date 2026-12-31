/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Conservative
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.NerveDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Cone
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SimplexCone
public import TauCeti.AlgebraicTopology.Quasicategory.Classification.Gluing
import TauCeti.AlgebraicTopology.Quasicategory.Classification.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.UndercategoryModel
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Equivalences under a member of the universal family

Let `c` be a vertex of the base of the universal family of `κ`-presentable symmetric monoidal
quasicategories. We consider a map `r` from the nerve of a category `L` to the undercategory of `c`
such that the associated family is equivalent to a strict diagram `Z` on `L`. Then `r` sends a
morphism of `L` to an equivalence if `Z` does.

## Main results

* `SSet.SimplexIndex.exists_lastObject_map_eq`: morphisms of `L` as last objects of simplices.
* `SSet.UniversalPresentableFamily.isEquivalence_map_of_coneFamily`

## References

* J. Lurie, *Higher Algebra*, Lemma 3.2.2.6.
-/

public section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SSet.InfinityOperad

namespace SSet

open QCat

open scoped Prod

/-- Every morphism of a category is the image of a map of simplices of the nerve under the functor
of last objects. -/
lemma SimplexIndex.exists_lastObject_map_eq {L : Type u} [SmallCategory L] {l l' : L}
    (f : l ⟶ l') : ∃ (t t' : SimplexIndex (nerve L)) (g : t ⟶ t'),
      Arrow.mk ((lastObject L).map g) = Arrow.mk f := by
  let s : (nerve L) _⦋1⦌ := ComposableArrows.mk₁ f
  refine ⟨_, _, homMk (x := (nerve L).map (SimplexCategory.δ 1).op s) (x' := s)
    (SimplexCategory.δ 1).op rfl, ?_⟩
  exact congrArg Arrow.mk (Category.id_comp f)

section

variable {L : Type u} [SmallCategory L]

private lemma isEquivalence_of_arrow_eq {Y : SSet.{u}} {l l' m m' : L} {f : l ⟶ l'} {g : m ⟶ m'}
    (h : Arrow.mk g = Arrow.mk f) (r : nerve L ⟶ Y)
    (hg : ((nerve.edgeMk g).map r).IsEquivalence) : ((nerve.edgeMk f).map r).IsEquivalence := by
  cases h
  exact hg

private lemma isCategoricalEquivalence_of_arrow_eq {Z : FinPointed.{u} × L ⥤ SSet.{u}}
    (hZ : ∀ l, Quasicategory (Z.obj l)) {l l' m m' : L} {f : l ⟶ l'} {g : m ⟶ m'}
    (h : Arrow.mk g = Arrow.mk f)
    (hf : IsCategoricalEquivalence (X := ⟨Z.obj (.mk 1, l), hZ _⟩) (Y := ⟨Z.obj (.mk 1, l'), hZ _⟩)
      (ObjectProperty.homMk (monoidFamily.transition Z f))) :
    IsCategoricalEquivalence (X := ⟨Z.obj (.mk 1, m), hZ _⟩) (Y := ⟨Z.obj (.mk 1, m'), hZ _⟩)
      (ObjectProperty.homMk (monoidFamily.transition Z g)) := by
  cases h
  exact hf

/-- Levelwise equivalent diagrams invert the same morphisms. -/
private lemma isCategoricalEquivalence_of_span {I : Type u} [SmallCategory I] {P Y Z : I ⥤ SSet.{u}}
    {a : P ⟶ Y} {b : P ⟶ Z} (ha : IsLevelwiseEquivalence a) (hb : IsLevelwiseEquivalence b)
    {i j : I} (f : i ⟶ j)
    (hf : IsCategoricalEquivalence (X := ⟨Z.obj i, hb.2.1 _⟩) (Y := ⟨Z.obj j, hb.2.1 _⟩)
      (ObjectProperty.homMk (Z.map f))) :
    IsCategoricalEquivalence (X := ⟨Y.obj i, ha.2.1 _⟩) (Y := ⟨Y.obj j, ha.2.1 _⟩)
      (ObjectProperty.homMk (Y.map f)) := by
  have := ha.1
  have := ha.2.1
  have := hb.2.1
  have hP : IsCategoricalEquivalence (X := ⟨P.obj i, inferInstance⟩)
      (Y := ⟨P.obj j, inferInstance⟩) (ObjectProperty.homMk (P.map f)) := by
    refine .of_comp_right (Z := ⟨Z.obj j, inferInstance⟩) (hb.2.2 j) ?_
    exact (congrArg IsCategoricalEquivalence
      (ObjectProperty.hom_ext _ (b.naturality f))).mpr ((hb.2.2 i).comp hf)
  refine .of_comp_left (X := ⟨P.obj i, inferInstance⟩) (ha.2.2 i) ?_
  exact (congrArg IsCategoricalEquivalence
    (ObjectProperty.hom_ext _ (a.naturality f))).mp (hP.comp (ha.2.2 j))

end

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌} {L : Type (w + 1)} [SmallCategory L]

namespace UniversalPresentableFamily

/-- An edge between last vertices in the undercategory of `c` is an equivalence if the transition
functor of the universal family between the cones is an equivalence. -/
theorem isEquivalence_map_lastVertex_of_cone
    {t t' : SimplexIndex (cosliceModel S.base c : SSet.{w + 1})} (g : t ⟶ t')
    (hg : IsCategoricalEquivalence
      (X := ⟨S.family.functor.obj (.mk 1, (SimplexIndex.cone c).obj t), inferInstance⟩)
      (Y := ⟨S.family.functor.obj (.mk 1, (SimplexIndex.cone c).obj t'), inferInstance⟩)
        (ObjectProperty.homMk
          (monoidFamily.transition S.family.functor ((SimplexIndex.cone c).map g)))) :
    ((nerve.edgeMk g).map (SimplexIndex.lastVertex _)).IsEquivalence := by
  refine (Edge.isEquivalence_map_iff_of_leftFibration (cosliceModelπ S.base c) _).1 ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (S.isEquivalence_map_lastVertex _ hg)
  have h := congrArg (fun k ↦ k.app (op ⦋1⦌) (nerve.edgeMk g).edge)
    (SimplexIndex.nerveMap_cone_comp_lastVertex c)
  refine (Edge.map_edge _ _).trans (Eq.trans ?_ ((h.trans ?_)))
  · exact congrArg ((SimplexIndex.lastVertex S.base).app _)
      ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap (SimplexIndex.cone c) g)).symm.trans
        (Edge.map_edge _ _))
  · exact ((Edge.map_edge _ _).trans (congrArg ((cosliceModelπ S.base c).app _)
      (Edge.map_edge _ _))).symm

/-- **Equivalences in classifying maps.** If the family which `r` defines is equivalent to the
strict diagram `Z`, then `r` inverts the morphisms which `Z` inverts. -/
theorem isEquivalence_map_of_coneFamily {r : nerve L ⟶ (cosliceModel S.base c : SSet.{w + 1})}
    {Z : FinPointed.{w + 1} × L ⥤ SSet.{w + 1}} (hZ : ∀ l, Quasicategory (Z.obj l))
    {P : FinPointed.{w + 1} × SimplexIndex (nerve L) ⥤ SSet.{w + 1}}
    {a : P ⟶ coneFamily S.family.functor (SimplexIndex.map r ⋙ SimplexIndex.cone c)}
    {b : P ⟶ (𝟭 _).prod (SimplexIndex.lastObject L) ⋙ Z} (ha : IsLevelwiseEquivalence a)
    (hb : IsLevelwiseEquivalence b) {l l' : L} (f : l ⟶ l')
    (hf : IsCategoricalEquivalence (X := ⟨Z.obj (.mk 1, l), hZ _⟩) (Y := ⟨Z.obj (.mk 1, l'), hZ _⟩)
      (ObjectProperty.homMk (monoidFamily.transition Z f))) :
    ((nerve.edgeMk f).map r).IsEquivalence := by
  obtain ⟨t, t', g, hg⟩ := SimplexIndex.exists_lastObject_map_eq f
  refine isEquivalence_of_arrow_eq hg r ?_
  have h₁ := isCategoricalEquivalence_of_span ha hb
    (𝟙 (FinPointed.mk.{w + 1} 1) ×ₘ g) (isCategoricalEquivalence_of_arrow_eq hZ hg hf)
  have h₂ := S.isEquivalence_map_lastVertex_of_cone ((SimplexIndex.map r).map g) h₁
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h₂
  have h := congrArg (fun k ↦ k.app (op ⦋1⦌) (nerve.edgeMk g).edge)
    ((SimplexIndex.nerveMap_map_lastVertex r).trans
      (congrArg (· ≫ r) (SimplexIndex.nerveMap_lastObject L).symm))
  refine (Edge.map_edge _ _).trans (Eq.trans ?_ (h.trans ?_))
  · exact congrArg ((SimplexIndex.lastVertex _).app _)
      ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap (SimplexIndex.map r) g)).symm.trans
        (Edge.map_edge _ _))
  · refine Eq.trans ?_ (Edge.map_edge _ _).symm
    exact congrArg (r.app _) ((Edge.map_edge _ _).symm.trans
      (congrArg Edge.edge (nerve.edgeMk_map_nerveMap (SimplexIndex.lastObject L) g)))

end UniversalPresentableFamily

end SSet

end
