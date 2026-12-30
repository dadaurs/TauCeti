/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorEvaluation
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.TensorHom
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.SimplicialUniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexDetection

/-!
# The tensor product of quasicategories with small colimits preserves colimits

Let `κ` be an uncountable regular cardinal and `A` an essentially small quasicategory with
`κ`-small colimits. The tensor product with `A` in the symmetric monoidal quasicategory of such
quasicategories is left adjoint to the internal hom out of `A`. In particular it preserves all
colimits.

## Main results

* `SSet.RexTensor.isCoCartesianPushforward_fold`: the left adjoint of the internal hom out of
  `A` is the pushforward of the family `T ↦ (A, T)` along the fold map.
* `SSet.RexTensor.preservesTensorColimits`: the tensor product preserves small colimits in each
  variable.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

/-- The simplicial nerve of a constant functor is constant. -/
lemma CategoryTheory.SimplicialNerve.simplicialNerveMap_constant {D C : Type u} [Category.{v} D]
    [SimplicialCategory D] [Category.{v} C] [SimplicialCategory C] (c : C) :
    simplicialNerveMap (EnrichedFunctor.constant (D := D) c) =
      SSet.const ((vertexEquiv C).symm c) := by
  ext n G
  refine (simplicialNerveMap_app _ _ _).trans ?_
  have h : (SSet.const ((vertexEquiv C).symm c)).app n G = SimplicialThickening.ofFunctor
      ((Monotone.functor (f := (ULift.down : ULift.{v} (Fin (n.unop.len + 1)) → _)) fun _ _ h ↦ h) ⋙
        (nerve C).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (nerveEquiv.symm c)) := by
    refine Eq.trans ?_ (fromNerve_app_apply C _ _)
    refine Eq.trans ?_ (NatTrans.naturality_apply (fromNerve C) _ _).symm
    exact congrArg ((SimplicialNerve C).map _) (vertexEquiv_symm_apply C c)
  refine Eq.trans ?_ h.symm
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun i j ↦ ?_
  ext m
  exact (congrArg (fun f ↦ f.app m PUnit.unit) (eHomEquiv_id SSet c)).symm

namespace SSet.RexTensor

variable {κ : Cardinal.{w}}

variable (κ) in
/-- The functor `T ↦ (T)` is the inclusion of the underlying quasicategory. -/
lemma simplicialNerveMap_singleFunctor : simplicialNerveMap (singleFunctor κ) =
    (underlyingIso.{w, w + 1} κ).hom ≫ (fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex).ι := by
  have h := MultilinearOperators.simplicialNerveMap_underlyingIso_hom (K := shape.{w, w + 1} κ)
    (P := objects.{w, w + 1} κ) (EnrichedFunctor.id SSet (RexSimplicial.{w, w + 1} κ))
  rw [simplicialNerveMap_id, Category.id_comp] at h
  refine .trans ?_ (congrArg (· ≫ (fiber _ _).ι) h).symm
  refine .trans ?_ (Category.assoc _ _ _).symm
  refine (simplicialNerveMap_comp _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (MultilinearOperators.fiberIso_hom_ι (.mk 1)).symm

variable {A : QCat.{w + 1}} (hA : IsRexObject κ A)

/-- The projections of the family `T ↦ (A, T)`. -/
private lemma isCoCartesianPushforward_proj (i : Fin 2) : IsCoCartesianPushforward
    (proj.{w, w + 1} κ) (nerve.edgeMk (FinPointed.ρ (n := .mk 2) i))
      (simplicialNerveMap (pairFunctor hA)) (simplicialNerveMap
        ((![EnrichedFunctor.constant (rexMk A hA), EnrichedFunctor.id SSet _] : Fin 2 → _) i) ≫
          (underlyingIso.{w, w + 1} κ).hom) := by
  let F : Fin (FinPointed.mk.{w + 2} 2).len → EnrichedFunctor SSet.{w + 1}
      (RexSimplicial.{w, w + 1} κ) (RexSimplicial.{w, w + 1} κ) :=
    (![EnrichedFunctor.constant (rexMk A hA), EnrichedFunctor.id SSet _] : Fin 2 → _)
  let e (n) := MultilinearOperators.fiberIso (shape.{w, w + 1} κ) (objects.{w, w + 1} κ)
    (IsRexObject.{w, w + 1} κ) (QCat.preservesCardinalSmallColimits.{w, w + 1} κ) n
  have h := (MultilinearOperators.transport (shape.{w, w + 1} κ) (objects.{w, w + 1} κ)
    (IsRexObject.{w, w + 1} κ) (QCat.preservesCardinalSmallColimits.{w, w + 1} κ) (.mk 2)
      i).isCoCartesianPushforward (simplicialNerveMap (Power.lift F) ≫ (e (.mk 2)).hom)
  have h₁ : (simplicialNerveMap (Power.lift F) ≫ (e (.mk 2)).hom) ≫ (fiber _ _).ι =
      simplicialNerveMap (pairFunctor hA) := by
    refine (Category.assoc _ _ _).trans (.trans (congrArg (_ ≫ ·)
      (MultilinearOperators.fiberIso_hom_ι (.mk 2))) ?_)
    exact (simplicialNerveMap_comp _ _).symm
  have h₂ : (simplicialNerveMap (Power.lift F) ≫ (e (.mk 2)).hom) ≫
      (MultilinearOperators.transport (shape.{w, w + 1} κ) (objects.{w, w + 1} κ)
        (IsRexObject.{w, w + 1} κ) (QCat.preservesCardinalSmallColimits.{w, w + 1} κ)
          (.mk 2) i).functor = simplicialNerveMap (F i) ≫ (underlyingIso.{w, w + 1} κ).hom := by
    refine .trans ?_ (MultilinearOperators.simplicialNerveMap_underlyingIso_hom (F i)).symm
    rw [MultilinearOperators.transport_functor, Category.assoc]
    refine (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (simplicialNerveMap_comp _ _).symm
  rw [h₁, h₂] at h
  exact h

/-- The projection of `(A, T)` to `A`. -/
lemma isCoCartesianPushforward_zero : IsCoCartesianPushforward (proj.{w, w + 1} κ)
    (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (0 : Fin 2))) (simplicialNerveMap (pairFunctor hA))
      (const ((underlyingIso.{w, w + 1} κ).hom.app _ ((vertexEquiv _).symm (rexMk A hA)))) := by
  have h := isCoCartesianPushforward_proj hA 0
  have h' : simplicialNerveMap (EnrichedFunctor.constant (D := RexSimplicial.{w, w + 1} κ)
      (rexMk A hA)) ≫ (underlyingIso.{w, w + 1} κ).hom =
        const ((underlyingIso.{w, w + 1} κ).hom.app _ ((vertexEquiv _).symm (rexMk A hA))) := by
    rw [simplicialNerveMap_constant, const_comp]
  exact h' ▸ h

/-- The projection of `(A, T)` to `T`. -/
lemma isCoCartesianPushforward_one : IsCoCartesianPushforward (proj.{w, w + 1} κ)
    (nerve.edgeMk (FinPointed.ρ (n := .mk 2) (1 : Fin 2))) (simplicialNerveMap (pairFunctor hA))
      (underlyingIso.{w, w + 1} κ).hom := by
  have h := isCoCartesianPushforward_proj hA 1
  have h' : simplicialNerveMap (EnrichedFunctor.id SSet (RexSimplicial.{w, w + 1} κ)) ≫
      (underlyingIso.{w, w + 1} κ).hom = (underlyingIso.{w, w + 1} κ).hom := by
    rw [simplicialNerveMap_id, Category.id_comp]
  exact h' ▸ h

variable (hκ : κ.IsRegular)

section Evaluation

variable {T E : QCat.{w + 1}} {hT : IsRexObject κ T} {hE : IsRexObject κ E}
  {m : T ⟶ ⟨rexFunctors κ A.obj E.obj, inferInstance⟩} {hm : PreservesCardinalSmallColimits m.hom κ}
  {k : A.obj ⊗ T.obj ⟶ E.obj}

/-- The morphism `(A, T) ⟶ (A, T')` given by a functor `T ⟶ T'`. -/
private noncomputable abbrev pairMap {T' : QCat.{w + 1}} {hT' : IsRexObject κ T'}
    (f : rexMk T hT ⟶ rexMk T' hT') :
    (pairFunctor hA).obj (rexMk T hT) ⟶ (pairFunctor hA).obj (rexMk T' hT') :=
  (eHomEquiv SSet).symm (eHomEquiv SSet f ≫ (pairFunctor hA).map _ _)

private lemma pairHom_vertex_app (hk) (l) (c) (a : op ⦋0⦌ ⟶ c) (v) :
    ((pairHom hA hT hE k hk).2 l).val.app c a v = k.app c ((pairIso hA hT l).hom.app c v) :=
  ihomObj₀Equiv_symm_app _ _ _

private lemma homEquiv'_rexHom_app {T T' : QCat.{w + 1}} (hT : IsRexObject κ T)
    (hT' : IsRexObject κ T') (m : T ⟶ T') (hm : PreservesCardinalSmallColimits m.hom κ)
    {c : SimplexCategoryᵒᵖ} (a : op ⦋0⦌ ⟶ c) (x : T.obj.obj c) :
    ((homEquiv' _ _ (rexHom hT hT' m hm)).val.val : ((ihom T.obj).obj T'.obj) _⦋0⦌).app c a x =
      m.hom.app c x := by
  have h : ((homEquiv' _ _ (rexHom hT hT' m hm)).val.val : ((ihom T.obj).obj T'.obj) _⦋0⦌) =
      (ihomObj₀Equiv _ _).symm m.hom := rexι_app_homEquiv' hT hT' m hm
  rw [h]
  exact ihomObj₀Equiv_symm_app _ _ _

/-- The composite of `(A, T) ⟶ (A, rexFunctors κ A E)` with the evaluation is the functor of two
variables that corresponds to `T ⟶ rexFunctors κ A E`. -/
private lemma pairMap_comp_evaluation (hk)
    (h : m.hom ≫ (rexFunctors κ A.obj E.obj).ι = curry k) :
    pairMap hA (rexHom hT (hA.rexFunctors hκ hE) m hm) ≫ (evaluation hκ hA).app (rexMk E hE) =
      pairHom hA hT hE k hk := by
  have hk' : A.obj ◁ m.hom ≫ evalMap κ A E = k := by
    refine (whiskerLeft_comp_assoc _ _ _ _).symm.trans ?_
    refine (congrArg (fun f ↦ A.obj ◁ f ≫ (ihom.ev A.obj).app E.obj) h).trans ?_
    exact (uncurry_eq _).symm.trans (uncurry_curry _)
  let f := rexHom hT (hA.rexFunctors hκ hE) m hm
  let u : (MultilinearOperators.mapping ((pairFunctor hA).obj (rexMk T hT))
      ((pairFunctor hA).obj (rexIhomObj hκ hA hE))) _⦋0⦌ :=
    ((pairFunctor hA).map (rexMk T hT) (rexIhomObj hκ hA hE)).app _ (homEquiv' _ _ f)
  let v := pairHom hA (hA.rexFunctors hκ hE) hE (evalMap κ A E) (isContinuous_evalMap hA hE)
  have huv : pairMap hA f ≫ (evaluation hκ hA).app (rexMk E hE) =
      MultilinearOperators.compSimplex u v := rfl
  refine huv.trans ?_
  refine MultilinearOperators.mapping_ext (f := (MultilinearOperators.compSimplex u v).2)
    fun l ↦ ?_
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext z
  let z₀ := z ⟨(0 : Fin 2), fold_toFun_two l 0⟩
  let z₁ := z ⟨(1 : Fin 2), fold_toFun_two l 1⟩
  refine .trans ?_ (pairHom_vertex_app hA hk l c a z).symm
  refine (compSimplex_app u v l c a z).trans ?_
  refine (pairHom_vertex_app hA (isContinuous_evalMap hA hE) l c a _).trans ?_
  refine .trans (b := (evalMap κ A E).app c (z₀, m.hom.app c z₁)) ?_ ?_
  · exact congrArg (fun y ↦ (evalMap κ A E).app c (z₀, y))
      (homEquiv'_rexHom_app hT (hA.rexFunctors hκ hE) m hm a z₁)
  · exact congrArg (fun q ↦ q.app c (z₀, z₁)) hk'

variable (hE) in
/-- The composite of the image of a universal arrow with the evaluation is coCartesian. -/
private lemma exists_isUniversalArrow {k : A.obj ⊗ T.obj ⟶ E.obj}
    (hk : ColimitSketch.IsLocalEquivalence
    (X := (ColimitSketch.ofSSet (shape.{w, w + 1} κ) A.obj).prod (.ofSSet _ T.obj))
      (Y := .ofSSet _ E.obj) k)
    (ε : Homotopy ((rexIhomFunctor hκ hA).hom ≫ simplicialNerveMap (pairFunctor hA))
      ((underlyingIso.{w, w + 1} κ).hom ≫ (fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex).ι))
    (hε : ε.h = (evaluation hκ hA).homotopy) :
    ∃ m : Edge ((vertexEquiv _).symm (rexMk T hT))
      ((rexIhomFunctor hκ hA).hom.app _ ((vertexEquiv _).symm (rexMk E hE))),
      IsUniversalArrow (rexIhomFunctor hκ hA).hom m ∧
      ∃ g : Edge ((simplicialNerveMap (pairFunctor hA)).app _ ((vertexEquiv _).symm (rexMk T hT)))
        (((underlyingIso.{w, w + 1} κ).hom ≫
          (fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex).ι).app _
            ((vertexEquiv _).symm (rexMk E hE))),
        g.IsCoCartesian (proj.{w, w + 1} κ) ∧
          HomotopyCategory.homMk (m.map (simplicialNerveMap (pairFunctor hA))) ≫
            HomotopyCategory.homMk (ε.component _) = HomotopyCategory.homMk g := by
  have hK := isCardinalShapeFamily_shape.{w, w + 1} κ
  have hk' := hk.isContinuous_comp
    ((hK.hasColimitsOfShapes_iff _).2 hE.hasCardinalSmallColimits) (f := 𝟙 _) fun _ _ hφ ↦ hφ
  obtain ⟨m, hm, h⟩ := exists_rexFunctors_ι_eq_curry hK hA hT hE hk'
  let m' := rexHom hT (hA.rexFunctors hκ hE) m hm
  refine ⟨arrowMk (rexIhom hκ hA) (d := rexMk E hE) m', isUniversalArrow_edgeMk _ _ fun Y ↦
    rlp_rexIhom_map_eHomWhiskerRight (hY := Y.property) hK hk m hm h, ?_⟩
  let n := pairHom hA hT hE k hk'
  have h₀ := (simplicialNerveMap_app_vertexEquiv_symm (pairFunctor hA) (rexMk T hT)).symm
  have h₁ := (simplicialNerveMap_app_vertexEquiv_symm (singleFunctor κ) (rexMk E hE)).symm.trans
    (congrArg (fun f ↦ f.app _ ((vertexEquiv _).symm (rexMk E hE)))
      (simplicialNerveMap_singleFunctor κ))
  have he : ((edgeMk n).ofEq h₀ h₁).edge = (edgeMk n).edge := Edge.ofEq_edge _ _ _
  refine ⟨(edgeMk n).ofEq h₀ h₁, (isCoCartesian_pairHom hk).of_edge_eq he.symm, ?_⟩
  obtain ⟨σ⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1 ((homMk_edgeMk_comp
    (pairMap hA m') ((evaluation hκ hA).app (rexMk E hE))).trans (congrArg (fun f ↦
      HomotopyCategory.homMk (edgeMk f)) (pairMap_comp_evaluation hA hκ hk' h)))
  refine HomotopyCategory.homMk_comp_homMk (.mk σ.simplex (σ.d₂.trans ?_) (σ.d₀.trans ?_)
    (σ.d₁.trans he.symm))
  · refine (Edge.ofEq_edge _ _ _).symm.trans ((congrArg Edge.edge
      (edgeMk_map_simplicialNerveMap (pairFunctor hA) m')).symm.trans ?_)
    exact congrArg ((simplicialNerveMap (pairFunctor hA)).app (op ⦋1⦌))
      (arrowMk_edge (rexIhom hκ hA) (d := rexMk E hE) m').symm
  · refine ((evaluation hκ hA).homotopy_edge (rexMk E hE)).symm.trans ?_
    rw [Homotopy.component_edge, hε]

end Evaluation

/-- The left adjoint of the internal hom out of `A` is the pushforward of `T ↦ (A, T)` along the
fold map. -/
theorem isCoCartesianPushforward_fold (hκ' : Cardinal.aleph0 < κ)
    {L : (⟨RexCardinal.{w, w + 1} κ, inferInstance⟩ : QCat) ⟶
      ⟨RexCardinal.{w, w + 1} κ, inferInstance⟩}
    (adj : Bicategory.Adjunction L (rexIhomFunctor hκ hA)) :
    IsCoCartesianPushforward (proj.{w, w + 1} κ) (nerve.edgeMk (FinPointed.fold (.mk 2)))
      (simplicialNerveMap (pairFunctor hA)) (L.hom ≫ (underlyingIso.{w, w + 1} κ).hom) := by
  let ε : Homotopy ((rexIhomFunctor hκ hA).hom ≫ simplicialNerveMap (pairFunctor hA))
      ((underlyingIso.{w, w + 1} κ).hom ≫ (fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex).ι) :=
    .mk' (evaluation hκ hA).homotopy
      ((SimplicialTransformation.ι₀_homotopy _).trans (simplicialNerveMap_comp _ _))
      ((SimplicialTransformation.ι₁_homotopy _).trans (simplicialNerveMap_singleFunctor κ))
  have hε : ε.h ≫ proj κ = snd _ _ ≫
      yonedaEquiv.symm (nerve.edgeMk (FinPointed.fold (.mk 2))).edge := by
    refine (evaluation hκ hA).homotopy_projection (MultilinearOperators.toFinPointed _ _)
      (b := .mk 2) (b' := .mk 1) (FinPointed.fold (.mk 2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun X Y y ↦ ?_) (fun X Y y ↦ ?_) fun Y ↦ ?_
    · rw [MultilinearOperators.homEquiv'_symm_apply]
      rfl
    · rw [MultilinearOperators.homEquiv'_symm_apply]
      rfl
    · refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact FinPointed.Hom.ext (funext fun j ↦
        (FinPointed.fold_toFun (n := .mk 2) j).trans (FinPointed.fold_toFun (n := .mk 2) j).symm)
  obtain ⟨H, hH, hc⟩ := exists_homotopy_isCoCartesian_of_adjunction adj (proj.{w, w + 1} κ) _ ε
    (isCoCartesianPushforward_zero hA).comp_eq hε fun T ↦ by
      obtain ⟨⟨T, hT⟩, rfl⟩ := (vertexEquiv _).symm.surjective T
      obtain ⟨E, hE, k, hk⟩ := hA.exists_isLocalEquivalence_prod hκ' hT
      exact ⟨_, exists_isUniversalArrow hA hκ hE hk ε rfl⟩
  refine ⟨.mk' H.h H.h₀ (H.h₁.trans (Category.assoc _ _ _).symm), hH, fun T ↦ ?_⟩
  exact (hc T).of_edge_eq (H.component_edge T)

include hκ in
/-- **Tensor products preserve small colimits in each variable.** -/
theorem preservesTensorColimits (hκ' : Cardinal.aleph0 < κ) :
    PreservesTensorColimits smallShape.{w, w + 2} (proj.{w, w + 1} κ) := by
  intro a
  let U := underlyingIso.{w, w + 1} κ
  obtain ⟨⟨A, hA⟩, h⟩ := (vertexEquiv _).symm.surjective (U.inv.app _ a)
  obtain rfl : a = U.hom.app _ ((vertexEquiv _).symm ⟨A, hA⟩) := by
    rw [h, ← NatTrans.comp_app_apply, U.inv_hom_id]
    rfl
  obtain ⟨L, ⟨adj⟩, -⟩ := exists_adjunction_rexIhom.{w, w} (hκ := hκ) (hA := hA) hκ'
  have hL := adj.leftAdjoint_preservesColimits.{w, w + 2}
  refine ⟨U.inv ≫ simplicialNerveMap (pairFunctor hA), U.inv ≫ L.hom ≫ U.hom, ?_, ?_, ?_, ?_⟩
  · have h := (isCoCartesianPushforward_zero hA).precomp U.inv
    rwa [comp_const] at h
  · have h := (isCoCartesianPushforward_one hA).precomp U.inv
    rwa [U.inv_hom_id] at h
  · exact (isCoCartesianPushforward_fold hA hκ hκ' adj).precomp U.inv
  · rw [preservesColimitsOfShapes_smallShape_iff]
    have h₁ : PreservesColimitsOfSize.{w, w + 2} U.inv := .of_isIso _
    have h₂ : PreservesColimitsOfSize.{w, w + 2} U.hom := .of_isIso _
    exact .comp U.inv (L.hom ≫ U.hom)

end SSet.RexTensor

/-- A tensor product which preserves small colimits in each variable preserves `κ`-small ones. -/
theorem SSet.PreservesTensorColimits.of_smallShape {κ : Cardinal.{w}} {ι : Type*}
    {K : ι → SSet.{max w u}} (hK : IsCardinalShapeFamily κ K) {X : SSet.{max w u}}
    {q : X ⟶ nerve FinPointed.{max w u}}
    [HasColimitsOfSize.{w, max w u} (fiber q (FinPointed.mk 1).vertex : SSet)]
    (h : PreservesTensorColimits smallShape.{w, u} q) : PreservesTensorColimits K q := by
  intro a
  obtain ⟨s, t, h₀, h₁, h₂, ht⟩ := h a
  have := (preservesColimitsOfShapes_smallShape_iff t).1 ht
  exact ⟨s, t, h₀, h₁, h₂, hK.preservesColimitsOfShapes
    (PreservesCardinalSmallColimits.of_preservesColimitsOfSize.{w, u} t κ)⟩

end
