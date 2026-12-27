/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Universal
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensor
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFibration
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Equivalence

/-!
# The tensor product of `κ`-presentable quasicategories

Let `κ` be an uncountable regular cardinal and `C j` finitely many `κ`-presentable quasicategories.
We construct a `κ`-presentable quasicategory `E = ⨂ C j` with a functor `m : ∏ C j ⟶ E` that
preserves small colimits in each variable and is universal with this property: for every locally
small quasicategory `D` with small colimits, restriction along `m` is a categorical equivalence
`Fun^L(E, D) ⟶ Fun^{L,…,L}(∏ C j, D)`. The functor `m` takes tuples of `κ`-compact objects to
`κ`-compact objects, and its restriction `∏ (C j)^κ ⟶ E^κ` is the universal functor that preserves
`κ`-small colimits in each variable. Thus `E = Ind_κ(⨂ (C j)^κ)`.

The universal property does not involve `κ`. Therefore the tensor product for `κ` agrees with
the tensor product for every larger cardinal, and with the tensor product of presentable
quasicategories.

## Main definitions

* `SSet.IsPresentableTensor C m`: the universal property.

## Main results

* `SSet.exists_isPresentableTensor`: the existence for `κ`-presentable quasicategories.
* `SSet.IsRexTensor.preservesCompactObjects_iff`: functors `E ⟶ D` that preserve `κ`-compact objects
  in terms of functors `∏ C j ⟶ D`.

Uniqueness is `SSet.ColimitSketch.IsUniversal.exists_isCategoricalEquivalence`.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w u w'

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

open QCat ColimitSketch

/-- The class of locally small quasicategories with small colimits. -/
@[expose]
def cocompleteObjects : ObjectProperty QCat.{w + 1} := fun D ↦
  IsLocallySmall.{w} D.obj ∧ HasColimitsOfSize.{w, w + 1} D.obj

/-- The class of quasicategories with `κ`-small colimits. -/
@[expose]
def cardinalCocompleteObjects (κ : Cardinal.{w}) : ObjectProperty QCat.{u} := fun D ↦
  D.obj.HasCardinalSmallColimits κ

lemma cardinalPresentableObjects.cocompleteObjects {κ : Cardinal.{w}} {C : QCat.{w + 1}}
    (h : cardinalPresentableObjects.{w, w + 1} κ C) : cocompleteObjects.{w} C :=
  have := h.1
  ⟨IsCardinalAccessible.isLocallySmall (κ := κ), h.2⟩

variable {J : Type}

/-- A functor `m : ∏ C j ⟶ E` exhibits `E` as the tensor product of the `C j` in presentable
quasicategories if it preserves small colimits in each variable, and restriction along `m` is a
categorical equivalence from the small colimit preserving functors `E ⟶ D` to the functors
`∏ C j ⟶ D` that preserve small colimits in each variable, for every locally small quasicategory `D`
with small colimits. -/
abbrev IsPresentableTensor (C : J → SSet.{w + 1}) {E : SSet.{w + 1}} (m : piObj C ⟶ E) : Prop :=
  IsUniversal (X := .pi fun j ↦ .ofSSet smallShape.{w, w + 1} (C j)) cocompleteObjects.{w} m

/-- A functor `m : ∏ A j ⟶ B` exhibits `B` as the tensor product of the `A j` in quasicategories
with `κ`-small colimits if it preserves `κ`-small colimits in each variable and is universal with
this property. -/
abbrev IsRexTensor (κ : Cardinal.{w}) (A : J → SSet.{w + 1}) {B : SSet.{w + 1}}
    (m : piObj A ⟶ B) : Prop :=
  IsUniversal (X := .pi fun j ↦ .ofSSet (RexTensor.shape.{w, w + 1} κ) (A j))
    (cardinalCocompleteObjects.{w, w + 1} κ) m

section Lemmas

variable {κ : Cardinal.{w}} {ι : Type w'} {K : ι → SSet.{max w u}} (hK : IsCardinalShapeFamily κ K)

include hK in
/-- Universal maps can be composed with categorical equivalences. -/
private lemma isUniversal_comp {X : ColimitSketch K} {B B' : QCat.{max w u}} {m : X.carrier ⟶ B.obj}
    (hm : IsUniversal (cardinalCocompleteObjects κ) m) {e : B ⟶ B'}
    (he : IsCategoricalEquivalence e) :
    IsUniversal (cardinalCocompleteObjects κ) (m ≫ e.hom) := by
  have he' : PreservesCardinalSmallColimits e.hom κ := he.preservesCardinalSmallColimits
  have hc : (ofSSet K B.obj).IsContinuous e.hom := (hK.preservesColimitsOfShapes_iff _).2 he'
  refine ⟨hm.isContinuous.comp hc, fun D hD ↦ ?_⟩
  have h₁ : IsCategoricalEquivalence
      (X := ⟨(ofSSet K B'.obj).functors D.obj, inferInstance⟩)
      (Y := ⟨(ofSSet K B.obj).functors D.obj, inferInstance⟩) (ObjectProperty.homMk
        (restrictFunctors (X := ofSSet K B.obj) (Y := ofSSet K B'.obj) e.hom fun _ ↦ hc.comp)) := by
    refine (he.pre_app D.obj).of_comp_fullEnhancedSubcategory_ι_eq (restrictFunctors_ι _ _)
      (fun x ↦ ?_) fun x y e he h ↦ ?_
    · obtain ⟨f, rfl⟩ := (ihomObj₀Equiv B'.obj D.obj).symm.surjective x
      rw [pre_app_app_ihomObj₀Equiv_symm]
      refine (Iff.of_eq (congrArg (ofSSet K B'.obj).IsContinuous
        (Equiv.apply_symm_apply (ihomObj₀Equiv B'.obj D.obj) _))).trans (Iff.trans ?_
          (Iff.of_eq (congrArg (ofSSet K B.obj).IsContinuous
            (Equiv.apply_symm_apply (ihomObj₀Equiv B.obj D.obj) _)).symm))
      exact (hK.preservesColimitsOfShapes_iff _).trans
        ((he.preservesCardinalSmallColimits_comp_left_iff
          (h := (ObjectProperty.homMk f : B' ⟶ D))).symm.trans
            (hK.preservesColimitsOfShapes_iff _).symm)
    · exact (hK.preservesColimitsOfShapes_iff _).2
        ((preservesCardinalSmallColimits_iff_of_isEquivalence e he).1
          ((hK.preservesColimitsOfShapes_iff _).1 h))
  have h₂ := h₁.comp (hm.isCategoricalEquivalence D hD)
  refine (congrArg IsCategoricalEquivalence ?_).mp h₂
  exact ObjectProperty.hom_ext _ (restrictFunctors_comp (D := D.obj)
    (fun _ ↦ hm.isContinuous.comp) (fun _ ↦ hc.comp) rfl fun _ ↦ (hm.isContinuous.comp hc).comp)

end Lemmas

section Existence

variable {κ : Cardinal.{w}}

/-- Extension of a functor from `κ`-compact objects preserves universality. -/
private lemma isPresentableTensor_of_isRexTensor [Finite J] {C : J → QCat.{w + 1}}
    (hC : ∀ j, cardinalPresentableObjects.{w, w + 1} κ (C j)) {E : QCat.{w + 1}}
    (hE : cardinalPresentableObjects.{w, w + 1} κ E)
    {m' : piObj (fun j ↦ (compactPart (C j) κ).obj) ⟶ (compactPart E κ).obj}
    (hm' : IsRexTensor κ _ m') : ∃ m : piObj (fun j ↦ (C j).obj) ⟶ E.obj,
      piObj.map (fun j ↦ (compactPartι (C j) κ).hom) ≫ m = m' ≫ (compactPartι E κ).hom ∧
        IsPresentableTensor (fun j ↦ (C j).obj) m := by
  have := fun j ↦ (hC j).1
  have := fun j ↦ (hC j).2
  have := hE.1
  have := hE.2
  have := hE.cocompleteObjects.1
  have hK := RexTensor.isCardinalShapeFamily_shape.{w, w + 1} κ
  have hι : (ofSSet (RexTensor.shape.{w, w + 1} κ) (compactPart E κ).obj).IsContinuous
      (compactPartι E κ).hom :=
    (hK.preservesColimitsOfShapes_iff _).2
      (inferInstanceAs (PreservesCardinalSmallColimits (E.obj.compactObjects κ).ι κ))
  have hr {D : SSet.{w + 1}} [Quasicategory D] [IsLocallySmall.{w} D]
      [HasColimitsOfSize.{w, w + 1} D] :=
    rlp_restrictFunctors_compactObjects (D := D) (fun j ↦ (C j).obj) κ hK
  -- Extend the composite of `m'` with the inclusion.
  obtain ⟨v', hv'⟩ := exists_functors_vertex
    (X := .pi fun j ↦ .ofSSet (RexTensor.shape.{w, w + 1} κ) (compactPart (C j) κ).obj)
    (m' ≫ (compactPartι E κ).hom) (hm'.isContinuous.comp hι)
  obtain ⟨v, hv⟩ := app_surjective_of_rlp_monomorphisms (hr (D := E.obj)) _ v'
  let m : piObj (fun j ↦ (C j).obj) ⟶ E.obj := ihomObj₀Equiv _ _ v.val
  have hm : (ColimitSketch.pi fun j ↦ .ofSSet smallShape.{w, w + 1} (C j).obj).IsContinuous m :=
    isContinuous_functors v
  have h : piObj.map (fun j ↦ (compactPartι (C j) κ).hom) ≫ m =
      m' ≫ (compactPartι E κ).hom := by
    have h₁ := restrictFunctors_app_val (isContinuous_piObjMap_ι_comp (fun j ↦ (C j).obj) κ hK)
      (v := v) (f := m) (Equiv.symm_apply_apply _ _).symm
    exact (ihomObj₀Equiv _ _).symm.injective (h₁.symm.trans ((congrArg Subtype.val hv).trans hv'))
  refine ⟨m, h, hm, fun D hD ↦ ?_⟩
  have := hD.1
  have := hD.2
  have hD' : D.obj.HasCardinalSmallColimits κ :=
    HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} D.obj κ
  exact isCategoricalEquivalence_restrictFunctors_of_comm
    (X := .pi fun j ↦ .ofSSet (RexTensor.shape.{w, w + 1} κ) (compactPart (C j) κ).obj)
    (X' := .pi fun j ↦ .ofSSet smallShape.{w, w + 1} (C j).obj)
    (Y := .ofSSet (RexTensor.shape.{w, w + 1} κ) (compactPart E κ).obj)
    (Y' := .ofSSet smallShape.{w, w + 1} E.obj)
    (isContinuous_piObjMap_ι_comp (fun j ↦ (C j).obj) κ hK) (fun _ ↦ hm.comp)
    (fun _ ↦ hm'.isContinuous.comp) (isContinuous_ι_comp E.obj κ hK) h
    (.of_rlp_monomorphisms (hr (D := D.obj))) (hm'.isCategoricalEquivalence D hD')
    (.of_rlp_monomorphisms (rlp_restrictFunctors_ι E.obj κ hK))

/-- **Existence of tensor products.** Let `κ` be an uncountable regular cardinal and `C j` finitely
many `κ`-presentable quasicategories. There is a `κ`-presentable quasicategory `E` with a functor
`m : ∏ C j ⟶ E` which exhibits `E` as the tensor product of the `C j` in presentable
quasicategories. The functor `m` restricts to a functor `m' : ∏ (C j)^κ ⟶ E^κ` on `κ`-compact
objects, which exhibits `E^κ` as the tensor product of the `(C j)^κ` in quasicategories with
`κ`-small colimits. -/
theorem exists_isPresentableTensor [Finite J] (hκ : Cardinal.aleph0 < κ) (hκ' : κ.IsRegular)
    (C : J → QCat.{w + 1}) (hC : ∀ j, cardinalPresentableObjects.{w, w + 1} κ (C j)) :
    ∃ (E : QCat.{w + 1}) (_ : cardinalPresentableObjects.{w, w + 1} κ E)
      (m : piObj (fun j ↦ (C j).obj) ⟶ E.obj)
      (m' : piObj (fun j ↦ (compactPart (C j) κ).obj) ⟶ (compactPart E κ).obj),
      piObj.map (fun j ↦ (compactPartι (C j) κ).hom) ≫ m = m' ≫ (compactPartι E κ).hom ∧
        IsPresentableTensor (fun j ↦ (C j).obj) m ∧ IsRexTensor κ _ m' := by
  have hK := RexTensor.isCardinalShapeFamily_shape.{w, w + 1} κ
  obtain ⟨T, ⟨hT, hT'⟩, k, hk⟩ := (RexTensor.hasTensors.{w, w + 1} hκ).exists_isLocalEquivalence
    (fun j ↦ (compactPart (C j) κ).obj) fun j ↦ ⟨inferInstance, (hC j).isRexObject_compactPart⟩
  obtain ⟨E, hE, e, he⟩ := hT'.exists_isCategoricalEquivalence_compactPart hκ'
  have h := isUniversal_comp.{w, w + 1} hK (B := ⟨T, hT⟩) (hk.isUniversal
    ((hK.hasColimitsOfShapes_iff _).2 hT'.hasCardinalSmallColimits)
      fun D hD ↦ (hK.hasColimitsOfShapes_iff _).2 hD) he
  obtain ⟨m, hm, hm'⟩ := isPresentableTensor_of_isRexTensor hC hE h
  exact ⟨E, hE, m, _, hm, hm', h⟩

/-- **Compact objects of a tensor product.** Let `E` be the tensor product of `κ`-presentable
quasicategories `C j`, with `κ`-compact objects the tensor product of the `(C j)^κ`. A functor
`F : E ⟶ D` to a `κ`-presentable quasicategory that preserves small colimits preserves `κ`-compact
objects exactly when the corresponding functor `∏ C j ⟶ D` takes tuples of `κ`-compact objects to
`κ`-compact objects. -/
theorem IsRexTensor.preservesCompactObjects_iff {C : J → QCat.{w + 1}} {E D : QCat.{w + 1}}
    (hE : cardinalPresentableObjects.{w, w + 1} κ E)
    (hD : cardinalPresentableObjects.{w, w + 1} κ D) {m : piObj (fun j ↦ (C j).obj) ⟶ E.obj}
    {m' : piObj (fun j ↦ (compactPart (C j) κ).obj) ⟶ (compactPart E κ).obj}
    (hm' : IsRexTensor κ _ m')
    (h : piObj.map (fun j ↦ (compactPartι (C j) κ).hom) ≫ m = m' ≫ (compactPartι E κ).hom)
    (F : E ⟶ D) [PreservesColimitsOfSize.{w, w + 1} F.hom] : PreservesCompactObjects F κ ↔
      ∀ x : (piObj fun j ↦ (C j).obj) _⦋0⦌, (∀ j, IsCardinalCompact (x j) κ) →
        IsCardinalCompact ((m ≫ F.hom).app _ x) κ := by
  have h₀ (y : (piObj fun j ↦ (compactPart (C j) κ).obj) _⦋0⦌) :
      m.app _ (fun j ↦ (y j).val) = (m'.app _ y).val := congrArg (fun q ↦ q.app _ y) h
  constructor
  · intro hF x hx
    have := h₀ fun j ↦ ⟨x j, (mem_compactObjects_obj_zero_iff _).2 (hx j)⟩
    refine hF (m.app _ x) ((congrArg (IsCardinalCompact · κ) this).mpr ?_)
    exact (mem_compactObjects_obj_zero_iff _).1 (m'.app _ _).property
  intro hF
  have := hE.1
  have := hE.2
  have := hD.1
  have := hD.2
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} E.obj κ
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} D.obj κ
  have := PreservesCardinalSmallColimits.of_preservesColimitsOfSize.{w, w + 1} F.hom κ
  have hK := RexTensor.isCardinalShapeFamily_shape.{w, w + 1} κ
  have hιE : PreservesCardinalSmallColimits (compactPartι E κ).hom κ :=
    inferInstanceAs (PreservesCardinalSmallColimits (E.obj.compactObjects κ).ι κ)
  have hιD : PreservesCardinalSmallColimits (compactPartι D κ).hom κ :=
    inferInstanceAs (PreservesCardinalSmallColimits (D.obj.compactObjects κ).ι κ)
  let A : QCat.{w + 1} := ⟨piObj fun j ↦ (compactPart (C j) κ).obj, inferInstance⟩
  -- The restriction of `F` to `κ`-compact tuples takes values in `D^κ`.
  let n : A ⟶ compactPart E κ := ObjectProperty.homMk m'
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : A ⟶ compactPart D κ,
      g₀ ≫ compactPartι D κ = n ≫ compactPartι E κ ≫ F := by
    suffices hr : Subcomplex.range (m' ≫ (compactPartι E κ).hom ≫ F.hom) ≤
        D.obj.compactObjects κ from
      ⟨ObjectProperty.homMk (Subcomplex.lift _ hr),
        ObjectProperty.hom_ext _ (Subcomplex.lift_ι _ hr)⟩
    rw [compactObjects_eq]
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun y ↦ ?_
    have := hF (fun j ↦ (y j).val) fun j ↦ (mem_compactObjects_obj_zero_iff _).1 (y j).property
    exact (congrArg (fun z ↦ IsCardinalCompact (F.hom.app _ z) κ) (h₀ y)).mp this
  classical
  have hg₀' : (ColimitSketch.pi fun j ↦ .ofSSet (RexTensor.shape.{w, w + 1} κ)
      (compactPart (C j) κ).obj).IsContinuous g₀.hom := by
    refine (isContinuous_pi_iff (X := fun j ↦ .ofSSet (RexTensor.shape.{w, w + 1} κ)
      (compactPart (C j) κ).obj) g₀.hom).2 fun j x ↦ (hK.preservesColimitsOfShapes_iff _).2 ?_
    refine (IsCardinalAccessible.preservesCardinalSmallColimits_comp_compactObjects_ι_iff _).1 ?_
    have := (hK.preservesColimitsOfShapes_iff _).1 ((isContinuous_pi_iff (X := fun j ↦
      .ofSSet (RexTensor.shape.{w, w + 1} κ) (compactPart (C j) κ).obj) _).1
        (hm'.isContinuous.comp ((hK.preservesColimitsOfShapes_iff ((compactPartι E κ).hom ≫
          F.hom)).2 inferInstance)) j x)
    refine (congrArg (PreservesCardinalSmallColimits · κ) ?_).mp this
    exact (congrArg (piObj.slice j x ≫ ·) (congrArg (·.hom) hg₀).symm).trans
      (Category.assoc _ _ _).symm
  obtain ⟨g, hg, ⟨a⟩⟩ := IsUniversal.exists_nonempty_iso (X := .pi fun j ↦ .ofSSet
    (RexTensor.shape.{w, w + 1} κ) (compactPart (C j) κ).obj) (hX := A.property) (m := n)
    (B := compactPart E κ) (D := compactPart D κ) hm'
      hD.isRexObject_compactPart.hasCardinalSmallColimits g₀ hg₀'
  have hg' : PreservesCardinalSmallColimits g.hom κ := (hK.preservesColimitsOfShapes_iff _).1 hg
  -- The functors `g` and `F` agree on `E^κ`.
  obtain ⟨b⟩ := IsUniversal.nonempty_iso (X := .pi fun j ↦ .ofSSet
    (RexTensor.shape.{w, w + 1} κ) (compactPart (C j) κ).obj) (hX := A.property) (m := n)
    (B := compactPart E κ) (D := D) hm' ‹D.obj.HasCardinalSmallColimits κ›
    (f := g ≫ compactPartι D κ) (g := compactPartι E κ ≫ F)
    ((hK.preservesColimitsOfShapes_iff _).2 (PreservesCardinalSmallColimits.comp _ _))
    ((hK.preservesColimitsOfShapes_iff _).2 (PreservesCardinalSmallColimits.comp _ _))
    ⟨(Bicategory.associator n g (compactPartι D κ)).symm ≪≫
      Bicategory.whiskerRightIso a (compactPartι D κ) ≪≫ eqToIso hg₀⟩
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso b
  intro x hx
  let y : (compactPart E κ).obj _⦋0⦌ := ⟨x, (mem_compactObjects_obj_zero_iff _).2 hx⟩
  have := (hα.map (evalAt y D.obj)).isCardinalCompact_iff (κ := κ)
  rw [evalAt_app_ihomObj₀Equiv_symm, evalAt_app_ihomObj₀Equiv_symm] at this
  exact this.1 ((mem_compactObjects_obj_zero_iff _).1 (g.hom.app _ y).property)

end Existence

end SSet

end
