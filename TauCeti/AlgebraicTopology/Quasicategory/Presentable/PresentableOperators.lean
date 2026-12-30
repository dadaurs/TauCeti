/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.OperatorRestriction
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensor
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.OfMono
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PresentationInduction
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactPartULift

/-!
# The symmetric monoidal quasicategory of presentable quasicategories

Let `κ` be a regular cardinal. We consider the simplicial category of finite sequences of
`κ`-presentable quasicategories, with morphisms given by the functors of several variables that
preserve small colimits in each variable, and its simplicial subcategory of the functors which take
tuples of `κ`-compact objects to `κ`-compact objects. Restriction to `κ`-compact objects is a
simplicial functor from the latter to the simplicial category of functors of several variables
between essentially small idempotent complete quasicategories with `κ`-small colimits. We show that
it is a trivial fibration on mapping spaces.

## Main definitions

* `SSet.PresentableTensor.objects κ`: the `κ`-presentable quasicategories.
* `SSet.PresentableTensor.compactRestriction κ`: restriction to `κ`-compact objects.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.7.10.
* J. Lurie, *Higher Algebra*, §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace SSet.PresentableTensor

open QCat

variable (κ : Cardinal.{w})

/-- The `κ`-presentable quasicategories, as a class of simplicial sets. -/
@[expose]
def objects (X : SSet.{max w u}) : Prop :=
  ∃ h : X.Quasicategory, cardinalPresentableObjects.{w, u} κ ⟨X, h⟩

instance : IsColimitClass smallShape.{w, u} (objects.{w, u} κ) where
  quasicategory hX := hX.choose
  hasColimitsOfShapes {X} hX := by
    obtain ⟨_, hX⟩ := hX
    exact hasColimitsOfShapes_smallShape_iff.2 hX.2

variable {κ}

private lemma isColimitCocone_of_comp_compactObjects_ι {L B : SSet.{max w u}}
    (φ : join L Δ[0] ⟶ B.compactObjects κ)
    (hφ : IsColimitCocone (φ ≫ (B.compactObjects κ).ι)) : IsColimitCocone φ := by
  have h := compactObjects_eq (C := B) (κ := κ)
  generalize B.compactObjects κ = S at *
  subst h
  exact isColimitCocone_of_comp_fullEnhancedSubcategory_ι _ _ hφ

private lemma isContinuous_comp_compactObjects_ι_iff {X : ColimitSketch (RexTensor.shape.{w, u} κ)}
    {B : SSet.{max w u}} (hB : objects.{w, u} κ B) {g : X.carrier ⟶ B.compactObjects κ} :
    X.IsContinuous (g ≫ (B.compactObjects κ).ι) ↔ X.IsContinuous g := by
  obtain ⟨_, h₁, h₂⟩ := hB
  have : IsCardinalAccessible B κ := h₁
  have : HasColimitsOfSize.{w, u} B := h₂
  have h' : PreservesColimitsOfShapes (RexTensor.shape.{w, u} κ) (B.compactObjects κ).ι :=
    ((RexTensor.isCardinalShapeFamily_shape.{w, u} κ).preservesColimitsOfShapes_iff _).2
      (inferInstanceAs (PreservesCardinalSmallColimits (B.compactObjects κ).ι κ))
  refine forall_congr' fun i ↦ forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
  rw [← Category.assoc]
  exact ⟨isColimitCocone_of_comp_compactObjects_ι _, h' i _⟩

/-- Lifting against restrictions of continuous functors, on maximal Kan complexes. -/
private lemma exists_lift_of_rlp {ι ι' : Type*} {K : ι → SSet.{u}} {K' : ι' → SSet.{u}}
    {X : ColimitSketch K'} {Y : ColimitSketch K} {k : X.carrier ⟶ Y.carrier} {D : SSet.{u}}
    [D.Quasicategory] (hk : ∀ f : Y.carrier ⟶ D, Y.IsContinuous f → X.IsContinuous (k ≫ f))
    (H : (MorphismProperty.monomorphisms SSet).rlp (ColimitSketch.restrictFunctors k hk))
    {S T : SSet.{u}} (j : S ⟶ T) [Mono j] {t : S ⟶ (ihom Y.carrier).obj D}
    (ht : Subcomplex.range t ≤ Y.functors D) {b : T ⟶ (ihom X.carrier).obj D}
    (hb : Subcomplex.range b ≤ X.functors D) (hb' : Subcomplex.range b ≤ SSet.core _)
    (hw : t ≫ (pre k).app D = j ≫ b) :
    ∃ q : T ⟶ (ihom Y.carrier).obj D, Subcomplex.range q ≤ Y.functors D ⊓ SSet.core _ ∧
      j ≫ q = t ∧ q ≫ (pre k).app D = b := by
  have hr := ColimitSketch.restrictFunctors_ι k hk
  have sq : CommSq (Subcomplex.lift t ht) j (ColimitSketch.restrictFunctors k hk)
      (Subcomplex.lift b hb) := ⟨by
    rw [← cancel_mono (X.functors D).ι, Category.assoc, Category.assoc, hr, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, hw]⟩
  have := H j ‹Mono j›
  have hl₁ := sq.fac_left
  have hl₂ := sq.fac_right
  refine ⟨sq.lift ≫ (Y.functors D).ι, le_inf ?_ ?_, ?_, ?_⟩
  · rintro _ _ ⟨x, rfl⟩
    exact (sq.lift.app _ x).property
  · refine (range_le_core_iff _).2 fun y ↦ ?_
    have hq : IsCategoricalEquivalence (X := ⟨(Y.functors D : SSet), inferInstance⟩)
        (Y := ⟨(X.functors D : SSet), inferInstance⟩)
        (ObjectProperty.homMk (ColimitSketch.restrictFunctors k hk)) :=
      .of_rlp_monomorphisms H
    refine Edge.IsEquivalence.mk'_app ((hq.isEquivalence_map_iff _).1 ?_) (Y.functors D).ι
    refine (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ _).1 ?_
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((range_le_core_iff b).1 hb' y)
    refine Eq.trans ?_ (congrArg (fun q ↦ (q ≫ (X.functors D).ι).app _ y) hl₂.symm)
    exact congrArg (fun q ↦ q.app _ y) (Subcomplex.lift_ι b hb).symm
  · rw [← Category.assoc, hl₁, Subcomplex.lift_ι]
  · rw [Category.assoc, ← hr, ← Category.assoc, hl₂, Subcomplex.lift_ι]

variable (κ)

/-- **The full subcategories of `κ`-compact objects** of `κ`-presentable quasicategories. The
functors of several variables which preserve small colimits in each variable and `κ`-compact objects
are determined by their restrictions to `κ`-compact objects. -/
@[expose, simps sub]
def compactRestriction : OperatorRestriction smallShape.{w, u} (objects.{w, u} κ)
    (RexTensor.shape.{w, u} κ) (RexTensor.objects.{w, u} κ) where
  sub X := X.compactObjects κ
  mem_iff {X n} x := by
    rw [compactObjects_eq]
    refine (mem_fullEnhancedSubcategory_obj_iff _ _).trans (forall_congr' fun v ↦ ?_)
    exact (mem_fullEnhancedSubcategory_obj_zero_iff (IsCardinalCompact · κ) _).symm
  prop := by
    rintro X ⟨_, hX⟩
    exact ⟨_, hX.isRexObject_compactPart⟩
  isContinuous {J _ A B} hA hB f hf g hg := by
    have (a : J) : (A a).Quasicategory := (hA a).choose
    have (a : J) : IsCardinalAccessible (A a) κ := (hA a).choose_spec.1
    have (a : J) : HasColimitsOfSize.{w, u} (A a) := (hA a).choose_spec.2
    refine (isContinuous_comp_compactObjects_ι_iff hB).1 ?_
    exact (congrArg (ColimitSketch.IsContinuous _) hg).mpr
      (ColimitSketch.isContinuous_piObjMap_ι_comp A κ
        (RexTensor.isCardinalShapeFamily_shape.{w, u} κ) f hf)
  exists_lift {J _ A B} hA hB S T j _ t ht b hb hw := by
    have hB' := hB
    have (a : J) : (A a).Quasicategory := (hA a).choose
    have (a : J) : IsCardinalAccessible (A a) κ := (hA a).choose_spec.1
    have (a : J) : HasColimitsOfSize.{w, u} (A a) := (hA a).choose_spec.2
    obtain ⟨_, h₁, h₂⟩ := hB'
    have : IsCardinalAccessible B κ := h₁
    have : HasColimitsOfSize.{w, u} B := h₂
    have := IsCardinalAccessible.isLocallySmall (C := B) (κ := κ)
    have hK := RexTensor.isCardinalShapeFamily_shape.{w, u} κ
    refine exists_lift_of_rlp (Y := .pi fun j ↦ .ofSSet _ (A j)) (D := B) _
      (ColimitSketch.rlp_restrictFunctors_compactObjects A κ (D := B) hK) j
      (ht.trans inf_le_left) ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦ ?_)
      ((range_le_core_iff _).2 fun y ↦ ?_) hw
    · refine (congrArg (ColimitSketch.IsContinuous _) (ihomObj₀Equiv_ihom_map_app _ _ _)).mpr ?_
      exact (isContinuous_comp_compactObjects_ι_iff hB).2
        ((mem_multilinear_obj_zero_iff _).1 (hb _ ⟨x, rfl⟩))
    · exact ((range_le_core_iff b).1 (hb.trans inf_le_right) y).mk'_app
        ((ihom _).map (B.compactObjects κ).ι)

end SSet.PresentableTensor

end
