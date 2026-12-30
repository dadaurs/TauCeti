/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.OperatorRestriction
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SequenceEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.QuasiInverse
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration

/-!
# Quasi-inverses of the restriction to full subcategories

We consider the restriction of functors of several variables to distinguished full subcategories,
from the operators on a class `P` of quasicategories which preserve these subcategories to the
operators on a class `P'`. Suppose that every object of `P'` is equivalent to the distinguished full
subcategory of an object of `P`. We show that the restriction has a quasi-inverse over finite
pointed sets. So it is an equivalence of `∞`-operads.

## Main results

* `SSet.OperatorRestriction.exists_quasiInverse`
* `SSet.OperatorRestriction.isCoCartesian_of_restriction`: coCartesian edges over inert maps are
  detected on the distinguished subcategories.
* `SSet.OperatorRestriction.isCoCartesian_restriction`: the converse.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' w'' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace SSet

private lemma unarySection_map {I : Type} [Subsingleton I] {A B : I → SSet.{u}} (φ : ∀ i, A i ⟶ B i)
    (i : I) : piObj.unarySection A i ≫ piObj.map φ = φ i ≫ piObj.unarySection B i := by
  have h₁ : (piObj.unarySection A i ≫ piObj.map φ) ≫ piObj.proj B i = φ i :=
    (congrArg (· ≫ φ i) (piObj.unarySection_proj A i)).trans (Category.id_comp _)
  refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
    (piObj.proj_unarySection B i).symm).trans ((Category.assoc _ _ _).symm.trans ?_))
  exact congrArg (· ≫ _) h₁

namespace OperatorRestriction

variable {ι : Type w'} {ι' : Type w''} {K : ι → SSet.{u}} {P : SSet.{u} → Prop}
  {K' : ι' → SSet.{u}} {P' : SSet.{u} → Prop} [IsColimitClass K P] [IsColimitClass K' P']
  (R : OperatorRestriction K P K' P') (PQ : ObjectProperty QCat.{u}) (W : QCat.FunctorProperty.{u})
  [W.IsMultiplicative] [hL : MultilinearOperators.IsLinearPart K' P' PQ W]

include PQ W hL in
/-- **The quasi-inverse of the restriction.** Suppose that every object of `P'` is equivalent to the
distinguished full subcategory of an object of `P`. Then the restriction of functors of several
variables to these subcategories has a quasi-inverse over finite pointed sets. -/
theorem exists_quasiInverse (hP : ∀ A : QCat.{u}, P' A.obj →
      ∃ (X : SSet.{u}) (_ : (R.sub X : SSet).Quasicategory), P X ∧
      ∃ f : A ⟶ ⟨R.sub X, inferInstance⟩, QCat.IsCategoricalEquivalence f) :
    ∃ (s : SimplicialNerve (MultilinearOperators K' P') ⟶
        SimplicialNerve (WideSubcategory R.preserving))
      (H : Homotopy (𝟙 _) (s ≫ simplicialNerveMap R.restriction)),
      H.h ≫ projection (MultilinearOperators.toFinPointed K' P') =
        fst _ _ ≫ projection (MultilinearOperators.toFinPointed K' P') ∧
      ∀ y, (H.component y).IsEquivalence := by
  have : InnerFibration (projection (MultilinearOperators.toFinPointed K' P')) := inferInstance
  refine exists_quasiInverse_over _ (simplicialNerveMap R.restriction)
    (fun n t b w ↦ exists_lift_boundary R.restriction R.rlp_restrictMap w) fun y ↦ ?_
  obtain ⟨⟨m, A, hA⟩, rfl⟩ := (vertexEquiv _).symm.surjective y
  have hq (i) : (A i).Quasicategory := IsColimitClass.quasicategory K' (hA i)
  choose X _ hX f hf using fun i ↦ hP ⟨A i, inferInstance⟩ (hA i)
  have hA' (i) : PQ ⟨A i, inferInstance⟩ := (hL.exists_prop (hA i)).choose_spec
  have hB' (i) : PQ ⟨R.sub (X i), inferInstance⟩ := (hL.exists_prop (R.prop (hX i))).choose_spec
  obtain ⟨g, hg, hg', -⟩ := MultilinearOperators.exists_edge_isEquivalence (K := K') (P := P')
    (PQ := PQ) (W := W) hA' hB' f hf
  let Z : WideSubcategory R.preserving := ⟨⟨m, X, hX⟩⟩
  have hZ : (simplicialNerveMap R.restriction).app _ ((vertexEquiv _).symm Z) =
    (vertexEquiv _).symm (R.subSequence Z.obj) := simplicialNerveMap_app_vertexEquiv_symm _ _
  refine ⟨(vertexEquiv _).symm Z, (edgeMk g).ofEq rfl hZ.symm,
    (Edge.isEquivalence_ofEq_iff _ _).2 hg, ?_⟩
  refine (congrArg _ (Edge.ofEq_edge _ _ _)).trans
    ((projection_app_edgeMk_edge (MultilinearOperators.toFinPointed K' P') g).trans ?_)
  have h₁ : (MultilinearOperators.toFinPointed K' P').map g = 𝟙 (FinPointed.mk m.len) :=
    congrArg (fun α : m ⟶ m ↦ (FinPointed.Hom.mk α.toFun α.map_zero :
      FinPointed.mk.{u + 1} m.len ⟶ .mk m.len)) hg'
  refine (congrArg (fun α ↦ (nerve.edgeMk α).edge) h₁).trans ?_
  refine Eq.trans ?_ (congrArg _ (projection_app_vertexEquiv_symm
    (MultilinearOperators.toFinPointed K' P') (⟨m, A, hA⟩ : MultilinearOperators K' P')).symm)
  exact (congrArg Edge.edge (nerve.edgeMk_id _)).trans (Edge.id_edge _)

variable {PQ W}

variable {R} in
omit [IsColimitClass K P] [IsColimitClass K' P'] in
/-- The underlying functor of the restriction. -/
lemma restrict_comp_ι {J : Type} {A : J → SSet.{u}} {B : SSet.{u}}
    {x : ((ihom (piObj A)).obj B) _⦋0⦌} (hx : R.Respects x) :
    ihomObj₀Equiv _ _ (restrict x hx) ≫ (R.sub B).ι =
      piObj.map (fun j ↦ (R.sub (A j)).ι) ≫ ihomObj₀Equiv _ _ x := by
  refine (ihomObj₀Equiv_ihom_map_app _ _ _).symm.trans ?_
  refine (congrArg _ (map_ι_restrict _ hx)).trans ?_
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective x
  rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
  exact congrArg (_ ≫ ·) (Equiv.apply_symm_apply (ihomObj₀Equiv (piObj A) B) g).symm

variable {R} in
/-- The underlying functor of the restriction of a functor with one variable. -/
private lemma unaryPart_restrictSimplex_comp_ι {X Y : WideSubcategory R.preserving} (f : X ⟶ Y)
    (j : Fin Y.obj.idx.len) (i : FinPointed.Hom.Over f.hom.1 j)
    [hs : Subsingleton (FinPointed.Hom.Over f.hom.1 j)] :
    MultilinearOperators.unaryPart (X := R.subSequence X.obj) (Y := R.subSequence Y.obj)
        (R.restrictSimplex f.hom f.property) j i (_hs := hs) ≫ (R.sub (Y.obj.fam j)).ι =
      (R.sub (X.obj.fam i.val)).ι ≫ MultilinearOperators.unaryPart f.hom j i := by
  refine (Category.assoc _ _ _).trans (
    (congrArg (_ ≫ ·) (restrict_comp_ι (R := R) (f.property j))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (unarySection_map (fun k : FinPointed.Hom.Over f.hom.1 j ↦
    (R.sub (X.obj.fam k.val)).ι) i)).trans ?_
  exact Category.assoc _ _ _

private lemma isCoCartesian_map_restriction_iff {X Y : WideSubcategory R.preserving} (f : X ⟶ Y) :
    ((edgeMk f).map (simplicialNerveMap R.restriction)).IsCoCartesian
        (projection (MultilinearOperators.toFinPointed K' P')) ↔
      (edgeMk (show R.subSequence X.obj ⟶ R.subSequence Y.obj from
        R.restrictSimplex f.hom f.property)).IsCoCartesian
          (projection (MultilinearOperators.toFinPointed K' P')) := by
  have h : ((edgeMk f).map (simplicialNerveMap R.restriction)).edge =
      (edgeMk (show R.subSequence X.obj ⟶ R.subSequence Y.obj from
        R.restrictSimplex f.hom f.property)).edge := by
    refine (congrArg Edge.edge (edgeMk_map_simplicialNerveMap _ f)).trans
      ((Edge.ofEq_edge _ _ _).trans (congrArg (fun k ↦ (edgeMk k).edge) ?_))
    refine (Equiv.symm_apply_eq _).2 ((SSet.unitHomEquiv _).injective ?_)
    refine Eq.trans ?_ (MultilinearOperators.homEquiv'_apply _).symm
    have hv : homEquiv' X Y f = ⟨f.hom, (R.mem_mappingSubcomplex_iff X Y _).2 f.property⟩ :=
      Subtype.ext ((congrArg (SSet.unitHomEquiv _) (WideSubcategory.eHomEquiv_ι f)).trans
        (MultilinearOperators.homEquiv'_apply f.hom))
    exact congrArg ((R.restrictMap X Y).app _) hv
  exact ⟨fun h' ↦ h'.of_edge_eq h, fun h' ↦ h'.of_edge_eq h.symm⟩

omit [IsColimitClass K P] [IsColimitClass K' P'] in
private lemma isCoCartesian_map_inclusion_iff {X Y : WideSubcategory R.preserving} (f : X ⟶ Y) :
    ((edgeMk f).map (simplicialNerveMap (WideSubcategory.simplicialInclusion
        R.preserving))).IsCoCartesian (projection (MultilinearOperators.toFinPointed K P)) ↔
      (edgeMk f.hom).IsCoCartesian (projection (MultilinearOperators.toFinPointed K P)) := by
  have h : ((edgeMk f).map (simplicialNerveMap (WideSubcategory.simplicialInclusion
      R.preserving))).edge = (edgeMk f.hom).edge :=
    (congrArg Edge.edge (edgeMk_map_simplicialNerveMap _ f)).trans
      ((Edge.ofEq_edge _ _ _).trans (congrArg (fun k ↦ (edgeMk k).edge)
        ((Equiv.symm_apply_eq _).2 (WideSubcategory.eHomEquiv_ι f))))
  exact ⟨fun h' ↦ h'.of_edge_eq h, fun h' ↦ h'.of_edge_eq h.symm⟩

/-- **Detection of coCartesian edges over inert maps.** Suppose that functors in `P` which respect
the distinguished subcategories are equivalences if their restrictions are. Then a morphism over an
inert map is coCartesian if its restriction is. -/
theorem isCoCartesian_of_restriction {PQ₀ : ObjectProperty QCat.{u}} {W₀ : QCat.FunctorProperty.{u}}
    [W₀.IsMultiplicative] [hL₀ : MultilinearOperators.IsLinearPart K P PQ₀ W₀]
    (hR : ∀ {A B : QCat.{u}} (_ : PQ₀ A) (_ : PQ₀ B) (k : A ⟶ B) (_ : W₀ k)
      (_ : (R.sub A.obj : SSet).Quasicategory) (_ : (R.sub B.obj : SSet).Quasicategory)
      (k₀ : (⟨R.sub A.obj, inferInstance⟩ : QCat) ⟶ ⟨R.sub B.obj, inferInstance⟩),
        QCat.IsCategoricalEquivalence k₀ → k₀.hom ≫ (R.sub B.obj).ι = (R.sub A.obj).ι ≫ k.hom →
          QCat.IsCategoricalEquivalence k)
    {X Y : WideSubcategory R.preserving} (f : X ⟶ Y) (hf : f.hom.1.IsInert)
    (h : ((edgeMk f).map (simplicialNerveMap R.restriction)).IsCoCartesian
      (projection (MultilinearOperators.toFinPointed K' P'))) :
    ((edgeMk f).map (simplicialNerveMap (WideSubcategory.simplicialInclusion
      R.preserving))).IsCoCartesian (projection (MultilinearOperators.toFinPointed K P)) := by
  refine (R.isCoCartesian_map_inclusion_iff f).2
    (MultilinearOperators.isCoCartesian_of_isCategoricalEquivalence_unaryPart PQ₀ W₀ hf
      fun j i hs ↦ ?_)
  have h₁ := @MultilinearOperators.isCategoricalEquivalence_unaryPart_of_isCoCartesian
    _ K' P' _ _ _ (R.restrictSimplex f.hom f.property) hf
      ((R.isCoCartesian_map_restriction_iff f).1 h) j i hs
  have hX := (hL₀.exists_prop (X.obj.prop i.val)).choose_spec
  have hY := (hL₀.exists_prop (Y.obj.prop j)).choose_spec
  have := IsColimitClass.quasicategory K (Y.obj.prop j)
  refine hR hX hY _ ((hL₀.functor_iff hX hY _).2 ?_)
    (IsColimitClass.quasicategory K' (R.prop (X.obj.prop i.val)))
    (IsColimitClass.quasicategory K' (R.prop (Y.obj.prop j))) _ h₁
      (unaryPart_restrictSimplex_comp_ι f j i (hs := hs))
  refine (isContinuous_pi_iff_of_subsingleton
    (A := fun i : FinPointed.Hom.Over f.hom.1 j ↦ X.obj.fam i.val) (i := i) K _).1 ?_
  have h₂ := ((mem_multilinear_obj_zero_iff _).1 (f.hom.2 j).property)
  exact (congrArg (ColimitSketch.IsContinuous _)
    (MultilinearOperators.proj_unaryPart f.hom j i)).mpr h₂

include PQ W hL in
/-- **Restriction of coCartesian edges over inert maps.** Suppose that the restrictions of
equivalences to the distinguished subcategories are equivalences. Then the restriction of a morphism
over an inert map is coCartesian if the morphism is. -/
theorem isCoCartesian_restriction
    (hR : ∀ {A B : QCat.{u}} (_ : P A.obj) (_ : P B.obj) (k : A ⟶ B)
      (_ : (R.sub A.obj : SSet).Quasicategory) (_ : (R.sub B.obj : SSet).Quasicategory)
      (k₀ : (⟨R.sub A.obj, inferInstance⟩ : QCat) ⟶ ⟨R.sub B.obj, inferInstance⟩),
        QCat.IsCategoricalEquivalence k → k₀.hom ≫ (R.sub B.obj).ι = (R.sub A.obj).ι ≫ k.hom →
          QCat.IsCategoricalEquivalence k₀)
    {X Y : WideSubcategory R.preserving} (f : X ⟶ Y) (hf : f.hom.1.IsInert)
    (h : ((edgeMk f).map (simplicialNerveMap (WideSubcategory.simplicialInclusion
      R.preserving))).IsCoCartesian (projection (MultilinearOperators.toFinPointed K P))) :
    ((edgeMk f).map (simplicialNerveMap R.restriction)).IsCoCartesian
      (projection (MultilinearOperators.toFinPointed K' P')) := by
  refine (R.isCoCartesian_map_restriction_iff f).2
    (MultilinearOperators.isCoCartesian_of_isCategoricalEquivalence_unaryPart PQ W hf
      fun j i hs ↦ ?_)
  have h₁ := @MultilinearOperators.isCategoricalEquivalence_unaryPart_of_isCoCartesian
    _ K P _ _ _ f.hom hf ((R.isCoCartesian_map_inclusion_iff f).1 h) j i hs
  exact hR (X.obj.prop i.val) (Y.obj.prop j) _
    (IsColimitClass.quasicategory K' (R.prop (X.obj.prop i.val)))
    (IsColimitClass.quasicategory K' (R.prop (Y.obj.prop j))) _ h₁
      (unaryPart_restrictSimplex_comp_ι f j i (hs := hs))

end OperatorRestriction

end SSet
