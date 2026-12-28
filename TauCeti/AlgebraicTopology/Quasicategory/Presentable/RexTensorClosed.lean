/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorColimits
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorCompact

/-!
# The symmetric monoidal structure on the compact objects of `RexCardinal κ`

Let `κ` be an uncountable regular cardinal. The unit of the symmetric monoidal quasicategory
`RexTensor κ` is `κ`-compact, and tensor products of `κ`-compact objects are `κ`-compact. So the
`κ`-compact objects are closed under the tensor product, and they form a symmetric monoidal
quasicategory.

## Main results

* `SSet.RexTensor.isTensorClosed_isCardinalCompact`: the `κ`-compact objects are closed under the
  tensor product.
* `SSet.RexTensor.symmetricMonoidal_compact`: the symmetric monoidal structure on them.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.SymmetricMonoidal

namespace SSet.RexTensor

variable {κ : Cardinal.{w}}

/-- An object of `RexCardinal κ` is `κ`-compact if and only if it is `κ`-compact as an object of the
underlying quasicategory of `RexTensor κ`. -/
lemma isCardinalCompact_underlyingIso_iff (x : RexCardinal.{w, w + 1} κ _⦋0⦌) :
    IsCardinalCompact ((underlyingIso.{w, w + 1} κ).hom.app _ x) κ ↔ IsCardinalCompact x κ := by
  let U := underlyingIso.{w, w + 1} κ
  let F : (⟨RexCardinal.{w, w + 1} κ, inferInstance⟩ : QCat) ⟶
    ⟨fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex, inferInstance⟩ :=
      ObjectProperty.homMk U.hom
  have : IsIso F := ⟨ObjectProperty.homMk U.inv, ObjectProperty.hom_ext _ U.hom_inv_id,
    ObjectProperty.hom_ext _ U.inv_hom_id⟩
  exact (QCat.IsCategoricalEquivalence.of_isIso F).isCardinalCompact_iff x κ

/-- The object of `RexTensor κ` given by a sequence with one member. -/
private lemma singleFunctor_vertex {E : QCat.{w + 1}} (hE : IsRexObject κ E) :
    (vertexEquiv _).symm ((singleFunctor κ).obj (rexMk E hE)) =
      ((underlyingIso.{w, w + 1} κ).hom.app _ ((vertexEquiv _).symm (rexMk E hE))).val :=
  (simplicialNerveMap_app_vertexEquiv_symm (singleFunctor κ) (rexMk E hE)).symm.trans
    (congrArg (fun f ↦ f.app _ ((vertexEquiv _).symm (rexMk E hE)))
      (simplicialNerveMap_singleFunctor κ))

/-- The objects of `RexTensor κ` over `⟨2⟩` are pairs. -/
lemma exists_eq_pair {y : RexTensor.{w, w + 1} κ _⦋0⦌}
    (hy : (proj.{w, w + 1} κ).app _ y = (FinPointed.mk 2).vertex) :
    ∃ (A T : QCat.{w + 1}) (hA : IsRexObject κ A) (hT : IsRexObject κ T),
      y = (vertexEquiv _).symm ((pairFunctor hA).obj (rexMk T hT)) := by
  obtain ⟨⟨⟨n⟩, fam, hfam⟩, rfl⟩ := (vertexEquiv _).symm.surjective y
  obtain rfl : n = 2 := congrArg FinPointed.len (nerveEquiv.symm.injective
    ((projection_app_vertexEquiv_symm (MultilinearOperators.toFinPointed _ _) _).symm.trans hy))
  obtain ⟨h₀, h₀'⟩ := hfam (0 : Fin 2)
  obtain ⟨h₁, h₁'⟩ := hfam (1 : Fin 2)
  refine ⟨_, _, h₀', h₁', congrArg (vertexEquiv _).symm ?_⟩
  have h : fam = ((pairFunctor h₀').obj (rexMk _ h₁')).fam := funext fun i ↦ match i with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  exact congrArg (fun p : {fam : Fin 2 → SSet.{w + 1} // ∀ i, objects.{w, w + 1} κ (fam i)} ↦
    (⟨.mk 2, p.val, p.property⟩ : Operators κ)) (Subtype.ext (a1 := ⟨fam, hfam⟩)
      (a2 := ⟨_, ((pairFunctor h₀').obj (rexMk _ h₁')).prop⟩) h)

private lemma isClosedUnderEquivalences_isCardinalCompact : IsClosedUnderEquivalences
    (X := (fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex : SSet))
      fun x ↦ IsCardinalCompact x κ :=
  isClosedUnderEquivalences_iff.2 fun _ _ _ he ↦ he.isCardinalCompact_iff.1

/-- If one coCartesian edge over a map to `⟨1⟩` has a `κ`-compact target, then all of them do. -/
private lemma isCardinalCompact_basePoint {E : QCat.{w + 1}} (hE : IsRexObject κ E)
    [hE' : IsCardinalCompact (C := RexCardinal.{w, w + 1} κ) ((vertexEquiv _).symm (rexMk E hE)) κ]
    {Y : Operators κ} {m : Y ⟶ (singleFunctor κ).obj (rexMk E hE)}
    (hm : (edgeMk m).IsCoCartesian (proj.{w, w + 1} κ)) {z : RexTensor.{w, w + 1} κ _⦋0⦌}
    {f : Edge ((vertexEquiv _).symm Y) z} (hf : f.IsCoCartesian (proj.{w, w + 1} κ))
    (h : (f.map (proj.{w, w + 1} κ)).edge =
      (nerve.edgeMk ((MultilinearOperators.toFinPointed _ _).map m)).edge)
    (hz : (proj.{w, w + 1} κ).app _ z = (FinPointed.mk 1).vertex) :
    IsCardinalCompact (fiber.basePoint (proj.{w, w + 1} κ) hz) κ := by
  have h₁ : (proj.{w, w + 1} κ).app _ ((vertexEquiv _).symm ((singleFunctor κ).obj (rexMk E hE))) =
      (FinPointed.mk 1).vertex := projection_app_vertexEquiv_symm _ _
  refine isClosedUnderEquivalences_isCardinalCompact.prop_of_isCoCartesian hm hf
    (((Edge.map_edge _ _).trans (projection_app_edgeMk_edge _ m)).trans h.symm) h₁ hz ?_
  have h₂ : fiber.basePoint (proj.{w, w + 1} κ) h₁ =
      (underlyingIso.{w, w + 1} κ).hom.app _ ((vertexEquiv _).symm (rexMk E hE)) :=
    Subtype.ext ((fiber.coe_basePoint _ _).trans (singleFunctor_vertex hE))
  rw [h₂]
  exact (isCardinalCompact_underlyingIso_iff _).2 hE'

section Unit

variable {Y : Operators κ} (hY : Y.idx = .mk 0) (l : Fin 1)

/-- The empty product. -/
private noncomputable def unitIso :
    piObj (fun i : FinPointed.Hom.Over (FinPointed.fold Y.idx) l ↦ Y.fam i.val) ≅ Δ[0] := by
  have : IsEmpty (Fin Y.idx.len) := by rw [hY]; exact inferInstanceAs (IsEmpty (Fin 0))
  exact
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := piObj.lift fun i ↦ (IsEmpty.false i.val).elim
      hom_inv_id := piObj.hom_ext fun i ↦ (IsEmpty.false i.val).elim
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }

private lemma isLocalEquivalence_unitIso : ColimitSketch.IsLocalEquivalence
    (X := .pi fun i : FinPointed.Hom.Over (FinPointed.fold Y.idx) l ↦
      .ofSSet (shape.{w, w + 1} κ) (Y.fam i.val)) (Y := ⟨Δ[0], fun _ _ ↦ False⟩)
        (unitIso hY l).hom := by
  have : IsEmpty (Fin Y.idx.len) := by rw [hY]; exact inferInstanceAs (IsEmpty (Fin 0))
  exact .of_iso (X := .pi fun i : FinPointed.Hom.Over (FinPointed.fold Y.idx) l ↦
      .ofSSet (shape.{w, w + 1} κ) (Y.fam i.val)) (Y := ⟨Δ[0], fun _ _ ↦ False⟩) (unitIso hY l)
    (fun _ _ ⟨i, _⟩ ↦ (IsEmpty.false i.val).elim) fun _ _ ↦ False.elim

end Unit

/-- The unit is `κ`-compact. -/
private lemma isCardinalCompact_unit (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    {y z : RexTensor.{w, w + 1} κ _⦋0⦌}
    (hy : (proj.{w, w + 1} κ).app _ y = (FinPointed.mk 0).vertex) {f : Edge y z}
    (hf : f.IsCoCartesian (proj.{w, w + 1} κ))
    (hf' : (f.map (proj.{w, w + 1} κ)).edge = (nerve.edgeMk (FinPointed.fold (.mk 0))).edge)
    (hz : (proj.{w, w + 1} κ).app _ z = (FinPointed.mk 1).vertex) :
    IsCardinalCompact (fiber.basePoint (proj.{w, w + 1} κ) hz) κ := by
  obtain ⟨⟨⟨n⟩, fam, hfam⟩, rfl⟩ := (vertexEquiv _).symm.surjective y
  obtain rfl : n = 0 := congrArg FinPointed.len (nerveEquiv.symm.injective
    ((projection_app_vertexEquiv_symm (MultilinearOperators.toFinPointed _ _) _).symm.trans hy))
  let Y : Operators κ := ⟨.mk 0, fam, hfam⟩
  obtain ⟨E, hE, k, hk, _⟩ := exists_isCardinalCompact_unit hκ hκ'
  have hE' := hE.hasCardinalSmallColimits
  have hk' (l : Fin 1) := (isLocalEquivalence_unitIso (Y := Y) rfl l).comp hk
  let m : Y ⟶ (singleFunctor κ).obj (rexMk E hE) :=
    ⟨FinPointed.fold (.mk 0), fun l ↦ ⟨(ihomObj₀Equiv _ _).symm ((unitIso (Y := Y) rfl l).hom ≫ k),
      (mem_multilinear_obj_zero_iff _).2 ((congrArg (ColimitSketch.IsContinuous _)
        ((ihomObj₀Equiv _ _).apply_symm_apply _)).mpr ((hk' l).isContinuous_comp
          (((isCardinalShapeFamily_shape.{w, w + 1} κ).hasColimitsOfShapes_iff _).2 hE')
            (f := 𝟙 _) fun _ _ hφ ↦ hφ))⟩⟩
  refine isCardinalCompact_basePoint hE (m := m)
    (MultilinearOperators.isCoCartesian_edgeMk _ fun l ↦ ?_) hf (hf'.trans ?_) hz
  · exact (congrArg (fun f ↦ ColimitSketch.IsLocalEquivalence
      (X := .pi fun i : FinPointed.Hom.Over (FinPointed.fold Y.idx) l ↦
        .ofSSet (shape.{w, w + 1} κ) (Y.fam i.val))
      (Y := .ofSSet _ E.obj) f) ((ihomObj₀Equiv _ _).apply_symm_apply _)).mpr (hk' l)
  · refine congrArg (fun φ ↦ (nerve.edgeMk φ).edge) (FinPointed.Hom.ext (funext fun j ↦ ?_))
    exact (FinPointed.fold_toFun (n := .mk 0) j).trans (FinPointed.fold_toFun (n := .mk 0) j).symm

/-- **Tensor products of compact objects.** Let `κ` be an uncountable regular cardinal. The
`κ`-compact objects are closed under the tensor product of `RexTensor κ`. -/
theorem isTensorClosed_isCardinalCompact (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    IsTensorClosed (proj.{w, w + 1} κ) fun x ↦ IsCardinalCompact x κ := by
  have : CoCartesianFibration (proj.{w, w + 1} κ) :=
    (symmetricMonoidal.{w, w + 1} hκ').toCoCartesianFibration
  refine isTensorClosed_of_unit_of_tensor isClosedUnderEquivalences_isCardinalCompact
    (fun y z hy f hf hf' hz ↦ isCardinalCompact_unit hκ hκ' hy hf hf' hz)
      fun y z hyP hy f hf hf' hz ↦ ?_
  obtain ⟨A, T, hA, hT, rfl⟩ := exists_eq_pair hy
  have hv := simplicialNerveMap_app_vertexEquiv_symm (pairFunctor hA) (rexMk T hT)
  -- Both members of the pair are compact.
  have key (i : Fin 2) {g : RexCardinal.{w, w + 1} κ ⟶
      (fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex : SSet)}
      (hg : IsCoCartesianPushforward (proj.{w, w + 1} κ)
        (nerve.edgeMk (FinPointed.ρ (n := .mk 2) i)) (simplicialNerveMap (pairFunctor hA)) g) :
      IsCardinalCompact (g.app _ ((vertexEquiv _).symm (rexMk T hT))) κ := by
    obtain ⟨c, hc, hc'⟩ := hg.exists_edge ((vertexEquiv _).symm (rexMk T hT))
    have hx := fiber.app_coe_obj₀ (proj.{w, w + 1} κ) (g.app _ ((vertexEquiv _).symm (rexMk T hT)))
    have h := (mem_fullSubcategory_obj_zero_iff _).1 (hv.symm ▸ hyP) c hc
      ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hc').2
        ((FinPointed.inert_iff _).2 (FinPointed.isInert_ρ _))) hx
    rwa [show fiber.basePoint (proj.{w, w + 1} κ) hx = _ from
      Subtype.ext (fiber.coe_basePoint _ _)] at h
  have hc (x : (fiber (proj.{w, w + 1} κ) (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
      (y : RexCardinal.{w, w + 1} κ _⦋0⦌) : (const x).app _ y = x :=
    congrArg Prod.snd (lift_id_const_app_zero x y)
  have hA' := (isCardinalCompact_underlyingIso_iff ((vertexEquiv _).symm (rexMk A hA))).1
    ((congrArg (IsCardinalCompact · κ) (hc _ _)).mp (key 0 (isCoCartesianPushforward_zero hA)))
  have hT' := (isCardinalCompact_underlyingIso_iff ((vertexEquiv _).symm (rexMk T hT))).1
    (key 1 (isCoCartesianPushforward_one hA))
  obtain ⟨E, hE, k, hk⟩ := hA.exists_isLocalEquivalence_prod hκ' hT
  have := isCardinalCompact_tensor hκ hκ' hA hT hE hk
  have := hE.hasCardinalSmallColimits
  refine isCardinalCompact_basePoint hE (m := pairHom hA hT hE k (hk.isContinuous_comp
    (((isCardinalShapeFamily_shape.{w, w + 1} κ).hasColimitsOfShapes_iff _).2 this) (f := 𝟙 _)
      fun _ _ hφ ↦ hφ)) (isCoCartesian_pairHom hk) hf (hf'.trans ?_) hz
  refine congrArg (fun φ ↦ (nerve.edgeMk φ).edge) (FinPointed.Hom.ext (funext fun j ↦ ?_))
  exact (FinPointed.fold_toFun (n := .mk 2) j).trans (FinPointed.fold_toFun (n := .mk 2) j).symm

/-- **The symmetric monoidal quasicategory of compact objects.** -/
theorem symmetricMonoidal_compact (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    SymmetricMonoidal ((fullSubcategory (proj.{w, w + 1} κ) fun x ↦ IsCardinalCompact x κ).ι ≫
      proj.{w, w + 1} κ) :=
  have := symmetricMonoidal.{w, w + 1} hκ'
  (isTensorClosed_isCardinalCompact hκ hκ').symmetricMonoidal

end SSet.RexTensor

end
