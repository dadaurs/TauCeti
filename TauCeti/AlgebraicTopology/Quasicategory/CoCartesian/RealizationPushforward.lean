/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModel
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Constant
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ColimitEdges
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors

/-!
# Realizations and coCartesian pushforward

Let `q : X ⟶ B` be a coCartesian fibration with fibrewise realizations: the realizations in the
fibres of `q` are realizations in `X`. Then the pushforward functors between the fibres of `q`
preserve realizations. We state this for the strict model of `q`, where the pushforward functors are
restrictions of coCartesian lifts, and for the evaluations of all coCartesian lifts of a diagram in
the base.

## Main results

* `SSet.isColimitCocone_of_comp_fiber_ι`: the inclusions of fibres reflect colimits of
  weakly contractible shapes.
* `SSet.HasFiberwiseRealizations.isColimitCocone_comp_fiber_ι`: they also preserve realizations.
* `SSet.HasFiberwiseRealizations.isColimitCocone_comp_eval`: realizations of coCartesian lifts are
  pointwise.
* `SSet.HasFiberwiseRealizations.isColimitCocone_comp_strictModel_map`: the pushforward functors of
  the strict model preserve realizations.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 4.3.1.9 and 4.3.1.10.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- The inclusions of the fibres of an inner fibration reflect colimits of weakly contractible
shapes. -/
theorem isColimitCocone_of_comp_fiber_ι [B.Quasicategory] [InnerFibration q] {K : SSet.{u}}
    [IsWeaklyContractible K] {b : B _⦋0⦌} {ψ : join K Δ[0] ⟶ (fiber q b : SSet)}
    (h : IsColimitCocone (ψ ≫ (fiber q b).ι)) : IsColimitCocone ψ :=
  .of_isPullback (fiber.isPullback q b) h
    (by
      rw [stdSimplex.isTerminalObj₀.hom_ext (ψ ≫ _) (const (yonedaEquiv (𝟙 Δ[0])))]
      exact isColimitCocone_const_of_isWeaklyContractible _)
    (by
      rw [fiber.ι_comp, comp_const]
      exact isColimitCocone_const_of_isWeaklyContractible _)

namespace HasFiberwiseRealizations

/-- If `q` has fibrewise realizations, then the inclusions of its fibres preserve realizations. -/
theorem isColimitCocone_comp_fiber_ι [B.Quasicategory] [InnerFibration q]
    (hq : HasFiberwiseRealizations q)
    {b : B _⦋0⦌} {ψ : join simplicialShape.{u} Δ[0] ⟶ (fiber q b : SSet)}
    (hψ : IsColimitCocone ψ) : IsColimitCocone (ψ ≫ (fiber q b).ι) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨ψ', hd, hψ', hψq⟩ := hasFiberwiseColimits_iff.1 hq b
    ((join.inl _ _ ≫ ψ) ≫ (fiber q b).ι) (by rw [Category.assoc, fiber.ι_comp, comp_const])
  have h : fiber.lift ψ' q b hψq ≫ (fiber q b).ι = ψ' := fiber.lift_ι _ _ _ _
  refine IsColimitCocone.comp_of_comp (φ := fiber.lift ψ' q b hψq)
    (isColimitCocone_of_comp_fiber_ι (by rwa [h])) hψ ?_ (by rwa [h])
  rw [← cancel_mono (fiber q b).ι, Category.assoc, h, hd]

variable [B.Quasicategory] [CoCartesianFibration q]

/-- **Realizations of coCartesian lifts are pointwise.** -/
theorem isColimitCocone_comp_eval (hq : HasFiberwiseRealizations q) {T : SSet.{u}} {φ : T ⟶ B}
    {ψ : join simplicialShape.{u} Δ[0] ⟶ (coCartesianLifts q φ : SSet)} (hψ : IsColimitCocone ψ)
    (t : T _⦋0⦌) {b : B _⦋0⦌} (h : φ.app _ t = b) :
    IsColimitCocone (ψ ≫ coCartesianLifts.eval q t h ≫ (fiber q b).ι) := by
  let z : Δ[0] _⦋0⦌ := yonedaEquiv (𝟙 _)
  obtain ⟨φ', rfl⟩ : ∃ φ' : T ⊗ Δ[0] ⟶ B, CartesianMonoidalCategory.lift (𝟙 T) (const z) ≫ φ' = φ :=
    ⟨fst _ _ ≫ φ, by rw [lift_fst_assoc, Category.id_comp]⟩
  let e := markedFamily.fiberIsoCoCartesianLifts q φ' z
  let p := markedFamily.ι q φ' Set.univ ≫ ihomFamily.π q φ'
  have hp : HasFiberwiseRealizations p := by
    refine hasFiberwiseColimits_iff.2 fun z d hd ↦ ?_
    obtain ⟨χ, h₁, h₂, h₃, -⟩ := markedFamily.exists_isColimitCocone_evalAt hq d hd
    exact ⟨χ, h₁, h₂, h₃⟩
  have hψ' : IsColimitCocone (ψ ≫ e.inv) := by
    have : InnerFibration p := inferInstance
    let F : (⟨coCartesianLifts q _, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber p z, inferInstance⟩ :=
      ObjectProperty.homMk e.inv
    have : IsIso F := ⟨ObjectProperty.homMk e.hom, ObjectProperty.hom_ext _ e.inv_hom_id,
      ObjectProperty.hom_ext _ e.hom_inv_id⟩
    exact (QCat.IsCategoricalEquivalence.of_isIso F).preservesColimitsOfShapes
      (fun _ : Unit ↦ simplicialShape.{u}) () ψ hψ
  have h₁ := markedFamily.isColimitCocone_comp_evalAt hq (hp.isColimitCocone_comp_fiber_ι hψ')
    (z := z) (stdSimplex.isTerminalObj₀.hom_ext _ _) t
  have h₂ : coCartesianLifts.eval q t h ≫ (fiber q b).ι = e.inv ≫ (fiber p z).ι ≫
      markedFamily.ι q φ' Set.univ ≫ ihomFamily.evalAt q φ' t := by
    have ht : φ'.app _ (t, z) = b :=
      (congrArg (φ'.app _) (lift_id_const_app_zero z t)).symm.trans h
    rw [← markedFamily.fiberEval_ι_eq_evalAt t ht, ← markedFamily.fiberIsoCoCartesianLifts_hom_eval,
      Category.assoc]
    exact (e.inv_hom_id_assoc _).symm
  rw [h₂]
  simpa only [Category.assoc] using h₁

/-- **The pushforward functors of the strict model preserve realizations.** -/
theorem isColimitCocone_comp_strictModel_map {C : Type u} [SmallCategory C] {q : X ⟶ nerve C}
    [CoCartesianFibration q] (hq : HasFiberwiseRealizations q) {c c' : C} (f : c ⟶ c')
    {ψ : join simplicialShape.{u} Δ[0] ⟶ (strictModel q).obj c} (hψ : IsColimitCocone ψ) :
    IsColimitCocone (ψ ≫ (strictModel q).map f ≫ strictModel.eval q c' ≫
      (fiber q (nerveEquiv.symm c')).ι) := by
  have h : (strictModel q).map f ≫ strictModel.eval q c' = coCartesianLifts.eval q
      (φ := nerveMap (Under.forget c))
      (nerveEquiv.symm ((Under.map f).obj (Under.mk (𝟙 c')))) rfl :=
    coCartesianLifts.restrict_comp_eval (q := q) (φ := nerveMap (Under.forget c))
      (φ' := nerveMap (Under.forget c')) (nerveMap (Under.map f)) rfl
      (nerveEquiv.symm (Under.mk (𝟙 c'))) rfl
  rw [reassoc_of% h]
  exact hq.isColimitCocone_comp_eval hψ _ _

end HasFiberwiseRealizations

end SSet
