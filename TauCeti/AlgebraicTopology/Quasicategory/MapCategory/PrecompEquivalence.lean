/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.MapCategory.TwoMorphism
public import TauCeti.CategoryTheory.Bicategory.Tower.Transport
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence

/-!
# Restriction of functors in the bicategory of quasicategories

Let `j : X ⟶ Y` be a functor of quasicategories and `M` a quasicategory. Many universal properties
say that restriction along `j` is an equivalence from a full subcategory of `Fun(Y, M)` to a full
subcategory of `Fun(X, M)`. We deduce the corresponding statement for the categories of 1-morphisms
in the bicategory of quasicategories.

## Main results

* `SSet.QCat.bijective_pre_map_of_isCategoricalEquivalence`: the statement on 2-morphisms, for maps
  of simplicial sets.
* `SSet.QCat.isPrecompEquivalence_of_isCategoricalEquivalence`: the statement in the bicategory.
-/

public section

universe u

open CategoryTheory Simplicial Opposite Bicategory MonoidalClosed

namespace SSet.QCat

open HomotopyCategory

section

variable {X Y M : SSet.{u}} [Quasicategory M] {j : X ⟶ Y}
  {P' : ((ihom Y).obj M) _⦋0⦌ → Prop} {P : ((ihom X).obj M) _⦋0⦌ → Prop}
  {q : (((ihom Y).obj M).fullEnhancedSubcategory P' : SSet) ⟶
    ((ihom X).obj M).fullEnhancedSubcategory P}
  (hq : q ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre j).app M)
  (hq' : IsCategoricalEquivalence
    (X := ⟨((ihom Y).obj M).fullEnhancedSubcategory P', inferInstance⟩)
    (Y := ⟨((ihom X).obj M).fullEnhancedSubcategory P, inferInstance⟩) (ObjectProperty.homMk q))

omit [Quasicategory M] in
include hq in
private lemma val_app_eq (x) : (q.app (op ⦋0⦌) x).val = ((pre j).app M).app (op ⦋0⦌) x.val :=
  congrArg (fun f : _ ⟶ (ihom X).obj M ↦ f.app (op ⦋0⦌) x) hq

omit [Quasicategory M] in
include hq in
private lemma property_comp {f : Y ⟶ M} (hf : P' ((ihomObj₀Equiv _ _).symm f)) :
    P ((ihomObj₀Equiv _ _).symm (j ≫ f)) := by
  let x : (((ihom Y).obj M).fullEnhancedSubcategory P' : SSet) _⦋0⦌ :=
    ⟨_, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hf⟩
  rw [← pre_app_app_ihomObj₀Equiv_symm]
  exact val_app_eq hq x ▸ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (q.app _ x).property

include hq hq' in
/-- If restriction along `j` is an equivalence between full subcategories of functors, then
restriction along `j` is bijective on morphisms between functors in these subcategories. -/
theorem bijective_pre_map_of_isCategoricalEquivalence {f g : Y ⟶ M}
    (hf : P' ((ihomObj₀Equiv _ _).symm f))
    (hg : P' ((ihomObj₀Equiv _ _).symm g)) :
    Function.Bijective ((MapCategory.pre j M).map : (.of f ⟶ .of g) → _) := by
  refine MapCategory.bijective_pre_map_of_bijective ?_
  let i := Subcomplex.ι (((ihom Y).obj M).fullEnhancedSubcategory P')
  have : IsFullyFaithful q := hq'.isFullyFaithful
  have : IsFullyFaithful (i ≫ (pre j).app M) := by
    rw [← hq]
    infer_instance
  let v (f : Y ⟶ M) (hf : P' ((ihomObj₀Equiv _ _).symm f)) :
      (((ihom Y).obj M).fullEnhancedSubcategory P' : SSet) _⦋0⦌ :=
    ⟨_, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hf⟩
  have h₁ : (mapHomotopyCategory i ⋙ mapHomotopyCategory ((pre j).app M)).FullyFaithful := by
    rw [← mapHomotopyCategory_comp]
    exact .ofFullyFaithful _
  exact (Function.Bijective.of_comp_iff _ ((Functor.FullyFaithful.ofFullyFaithful
    (mapHomotopyCategory i)).homEquiv (X := mk (v f hf)) (Y := mk (v g hg))).bijective).1
      h₁.homEquiv.bijective

include hq hq' in
private lemma exists_isIso_cls {g : X ⟶ M} (hg : P ((ihomObj₀Equiv _ _).symm g)) :
    ∃ f : Y ⟶ M, P' ((ihomObj₀Equiv _ _).symm f) ∧
      ∃ H : Homotopy (j ≫ f) g, IsIso (MapCategory.cls H) := by
  obtain ⟨x, e, he⟩ := ((isCategoricalEquivalence_iff _).1 hq').2
    ⟨_, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hg⟩
  obtain ⟨x, hx⟩ := x
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective x
  let e' := e.map (Subcomplex.ι _)
  let d : Edge ((ihomObj₀Equiv _ _).symm (j ≫ f)) ((ihomObj₀Equiv _ _).symm g) :=
    .mk e'.edge (e'.src_eq.trans ((val_app_eq hq _).trans (pre_app_app_ihomObj₀Equiv_symm _ _)))
      e'.tgt_eq
  refine ⟨f, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hx, ihomEdgeEquiv _ _ d,
    (MapCategory.isIso_cls_iff_isEquivalence _).2 ?_⟩
  rw [Equiv.symm_apply_apply]
  exact (Edge.isEquivalence_iff_of_edge_eq (e := e') (e' := d) rfl).1 (he.map (Subcomplex.ι _))

end

/-- **Restriction in the bicategory of quasicategories.** Suppose that restriction along
`j : X ⟶ Y` is an equivalence from the full subcategory of `Fun(Y, M)` on the functors satisfying
`Q'` to the full subcategory of `Fun(X, M)` on the functors satisfying `Q`. Then composition with
`j` is an equivalence of the corresponding categories of 1-morphisms. -/
theorem isPrecompEquivalence_of_isCategoricalEquivalence {X Y M : QCat.{u}} {j : X ⟶ Y}
    {P' : ((ihom Y.obj).obj M.obj) _⦋0⦌ → Prop} {P : ((ihom X.obj).obj M.obj) _⦋0⦌ → Prop}
    {q : (((ihom Y.obj).obj M.obj).fullEnhancedSubcategory P' : SSet) ⟶
      ((ihom X.obj).obj M.obj).fullEnhancedSubcategory P}
    (hq : q ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre j.hom).app M.obj)
    (hq' : IsCategoricalEquivalence
      (X := ⟨((ihom Y.obj).obj M.obj).fullEnhancedSubcategory P', inferInstance⟩)
      (Y := ⟨((ihom X.obj).obj M.obj).fullEnhancedSubcategory P, inferInstance⟩)
      (ObjectProperty.homMk q)) {Q' : (Y ⟶ M) → Prop} {Q : (X ⟶ M) → Prop}
    (hQ' : ∀ f, Q' f ↔ P' ((ihomObj₀Equiv _ _).symm f.hom))
    (hQ : ∀ f, Q f ↔ P ((ihomObj₀Equiv _ _).symm f.hom)) : IsPrecompEquivalence j Q' Q where
  comp f hf := (hQ _).2 (property_comp hq ((hQ' f).1 hf))
  exists_iso g hg := by
    obtain ⟨f, hf, H, hH⟩ := exists_isIso_cls hq hq' ((hQ g).1 hg)
    let f' : Y ⟶ M := ObjectProperty.homMk f
    have := (isIso_homotopyClass₂_iff_isIso_cls (f := j ≫ f') (g := g) H).2 hH
    exact ⟨f', (hQ' f').2 hf, ⟨@asIso _ _ _ _ _ this⟩⟩
  bijective {f g} hf hg := by
    refine (Function.Bijective.of_comp_iff' (bijective_toMapCategory_map (j ≫ f) (j ≫ g)) _).1 ?_
    have : (toMapCategory X M).map ∘ (fun η : f ⟶ g ↦ j ◁ η) =
        (MapCategory.pre j.hom M.obj).map ∘ (toMapCategory Y M).map :=
      funext (toMapCategory_map_whiskerLeft j)
    rw [this]
    exact (bijective_pre_map_of_isCategoricalEquivalence hq hq' ((hQ' f).1 hf) ((hQ' g).1 hg)).comp
      (bijective_toMapCategory_map f g)

end SSet.QCat

end
