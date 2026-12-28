/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.BinaryProduct
public import TauCeti.Condensed.Light.TensorProduct
public import TauCeti.Topology.Category.LightProfinite.Sequence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.ConvolutionFunctoriality
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.EquivalentFunctors

/-!
# The tensor product of two light condensed spectra

We fix a functor `(M, N) ↦ M ⊗ N` on light condensed spectra which preserves small colimits in each
variable and satisfies `𝕊[S] ⊗ 𝕊[T] ≃ 𝕊[S × T]`. Functors which preserve small colimits in each
variable are determined by their values on the objects `𝕊[S]`. We deduce the unit constraint, and
the associativity constraint in which the middle factor is some `𝕊[S]`.

## Main definitions

* `LightProfinite.condensedSpectra.freeOn`: the functor `S ↦ 𝕊[S]` on light profinite sets.
* `LightProfinite.condensedSpectra.tensor`: the functor `(M, N) ↦ M ⊗ N`.

## Main results

* `LightProfinite.condensedSpectra.isContinuous_tensor`
* `LightProfinite.condensedSpectra.freeOn_tensor`
* `LightProfinite.condensedSpectra.equivalentFunctors_of_freeOn`,
  `LightProfinite.condensedSpectra.equivalentFunctors_of_freeOn_tensorHom`: uniqueness of functors
  in one and in two variables.
* `LightProfinite.condensedSpectra.equivalentFunctors_unit_tensor`: `𝕊[pt] ⊗ M ≃ M`.
* `LightProfinite.condensedSpectra.equivalentFunctors_tensor_assoc`:
  `M ⊗ (𝕊[S] ⊗ N) ≃ (M ⊗ 𝕊[S]) ⊗ N`.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lecture 5.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  ColimitSketch TauCeti SSet.QCat

namespace LightProfinite.condensedSpectra

/-- The functor `S ↦ 𝕊[S]`, on the nerve of the category of light profinite sets. -/
@[expose]
noncomputable def freeOn : nerve LightProfinite.{u} ⟶ condensedSpectra.{u} :=
  (nerve.opOpIso _).hom ≫ free.{u}

/-- The object `𝕊[S]`. -/
@[expose]
noncomputable def freeObj (S : LightProfinite.{u}) : (condensedSpectra.{u} : SSet) _⦋0⦌ :=
  freeOn.app _ (nerve.objVertex S)

/-- **The tensor product** of two light condensed spectra. -/
noncomputable def tensor :
    (condensedSpectra.{u} : SSet) ⊗ condensedSpectra.{u} ⟶ condensedSpectra.{u} :=
  (piObj.finTwoIso fun _ : Fin 2 ↦ (condensedSpectra.{u} : SSet)).hom ≫
    (exists_tensor.{u} (Fin 2)).choose

/-- The tensor product of two light condensed spectra is given by a tensor product of families. -/
lemma exists_eq_tensor :
    ∃ t : (piObj fun _ : Fin 2 ↦ (condensedSpectra.{u} : SSet)) ⟶ condensedSpectra.{u},
      (ColimitSketch.pi fun _ : Fin 2 ↦
        .ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet)).IsContinuous t ∧
      EquivalentFunctors (piObj.map (fun _ : Fin 2 ↦ free.{u}) ≫ t)
        (nerveProductOp LightProfinite.{u} (Fin 2) ≫ free.{u}) ∧
      tensor.{u} = (piObj.finTwoIso fun _ : Fin 2 ↦ (condensedSpectra.{u} : SSet)).hom ≫ t :=
  ⟨_, (exists_tensor.{u} (Fin 2)).choose_spec.1, (exists_tensor.{u} (Fin 2)).choose_spec.2, rfl⟩

/-- The sketch of all small colimits in light condensed spectra. -/
private noncomputable abbrev A : ColimitSketch smallShape.{u, u + 1} :=
  .ofSSet _ (condensedSpectra.{u} : SSet)

/-- Preservation of small colimits in each variable. -/
lemma isContinuous_prod_condensedSpectra_iff {D : SSet.{u + 1}}
    (F : (condensedSpectra.{u} : SSet) ⊗ condensedSpectra.{u} ⟶ D) :
    ((ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet)).prod
      (ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet))).IsContinuous F ↔
      (∀ N, PreservesColimitsOfShapes smallShape.{u, u + 1} (lift (𝟙 _) (const N) ≫ F)) ∧
        ∀ M, PreservesColimitsOfShapes smallShape.{u, u + 1} (lift (const M) (𝟙 _) ≫ F) :=
  isContinuous_prod_iff _

/-- The tensor product preserves small colimits in each variable. -/
theorem isContinuous_tensor : ((ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet)).prod
    (ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet))).IsContinuous tensor.{u} :=
  (isLocalEquivalence_finTwo fun _ : Fin 2 ↦ A.{u}).isContinuous_comp
    (hasColimitsOfShapes_smallShape_iff.2 inferInstance) (exists_tensor.{u} (Fin 2)).choose_spec.1

/-- **Tensor products of free objects.** There is a natural equivalence
`𝕊[S] ⊗ 𝕊[T] ≃ 𝕊[S × T]`. -/
theorem freeOn_tensor : EquivalentFunctors ((freeOn.{u} ⊗ₘ freeOn.{u}) ≫ tensor.{u})
    (nerve.tensor LightProfinite.{u} ≫ freeOn.{u}) := by
  let i := piObj.finTwoIso fun _ : Fin 2 ↦ nerve LightProfinite.{u}
  let o := (nerve.opOpIso LightProfinite.{u}).hom
  have h₁ : (freeOn.{u} ⊗ₘ freeOn.{u}) ≫ tensor.{u} = (i.hom ≫ piObj.map fun _ : Fin 2 ↦ o) ≫
      piObj.map (fun _ : Fin 2 ↦ free.{u}) ≫ (exists_tensor.{u} (Fin 2)).choose := by
    rw [tensor, ← Category.assoc, ← Category.assoc]
    congr 1
    exact piObj.hom_ext fun j ↦ by fin_cases j <;> rfl
  have h₂ : (i.hom ≫ piObj.map fun _ : Fin 2 ↦ o) ≫ nerveProductOp LightProfinite.{u} (Fin 2) ≫
      free.{u} = (i.hom ≫ nerveProduct LightProfinite.{u} (Fin 2)) ≫ freeOn.{u} := by
    have := lift_opOpIso_nerveProductOp (C := LightProfinite.{u}) (S := Fin 2)
      (fun j ↦ i.hom ≫ piObj.proj _ j)
    have h₃ : piObj.lift (fun j ↦ (i.hom ≫ piObj.proj _ j) ≫ o) =
      i.hom ≫ piObj.map fun _ : Fin 2 ↦ o := piObj.hom_ext fun j ↦ rfl
    have h₄ : piObj.lift (fun j ↦ i.hom ≫ piObj.proj _ j) = i.hom := piObj.hom_ext fun j ↦ rfl
    rw [h₃, h₄] at this
    rw [← Category.assoc, this, freeOn]
    simp only [Category.assoc]
  have h := (exists_tensor.{u} (Fin 2)).choose_spec.2.comp_left
    (i.hom ≫ piObj.map fun _ : Fin 2 ↦ o)
  rw [h₂] at h
  rw [h₁]
  exact h.trans (nerve.equivalentFunctors_finTwoIso_nerveProduct.comp_right _)

/-! ### Uniqueness -/

section Uniqueness

variable {D : QCat.{u + 1}} (hD : cocompleteStable.{u} D)

private lemma free_eq : free.{u} = (nerve.opOpIso LightProfinite.{u}).inv ≫ freeOn.{u} := by
  rw [freeOn, Iso.inv_hom_id_assoc]

include hD in
/-- **Uniqueness in one variable.** Functors from light condensed spectra which preserve small
colimits are equivalent if their restrictions along `S ↦ 𝕊[S]` are. -/
theorem equivalentFunctors_of_freeOn {F G : condensedSpectra.{u} ⟶ D.obj}
    (hF : PreservesColimitsOfShapes smallShape.{u, u + 1} F)
    (hG : PreservesColimitsOfShapes smallShape.{u, u + 1} G)
    (h : EquivalentFunctors (freeOn.{u} ≫ F) (freeOn.{u} ≫ G)) : EquivalentFunctors F G := by
  refine (isUniversal_free.isRestrictionEquivalence hD).equivalentFunctors
    ((isContinuous_ofSSet_iff _).2 hF) ((isContinuous_ofSSet_iff _).2 hG) ?_
  have h' := h.comp_left (nerve.opOpIso LightProfinite.{u}).inv
  rw [← Category.assoc, ← Category.assoc, ← free_eq] at h'
  exact h'

include hD in
private lemma isRestrictionEquivalence_free_tensorHom :
    IsRestrictionEquivalence ((ofCones.{u} coverCones.{u}).prod (ofCones.{u} coverCones.{u}))
      (A.{u}.prod A.{u}) ((nerve LightProfinite.{u}ᵒᵖ).op ◁ free.{u} ≫ free.{u} ▷ _) D.obj := by
  have hD' := cocompleteStable_functors_coverCones D hD
  have hA : cocompleteStable.{u} ⟨A.{u}.functors D.obj, inferInstance⟩ :=
    (cocompleteStable_iff_of_isCategoricalEquivalence _
      (isUniversal_free.isRestrictionEquivalence hD).choose_spec).2 hD'
  have hc := hasColimitsOfShapes_smallShape_iff.2 hD.2.1
  exact (IsRestrictionEquivalence.prodLeft (ofCones.{u} coverCones.{u}) hc
    (isUniversal_free.isRestrictionEquivalence hD')).comp
      (.prodRight A.{u} hc (isUniversal_free.isRestrictionEquivalence hA))

include hD in
/-- **Uniqueness in two variables.** Functors of two light condensed spectra which preserve small
colimits in each variable are equivalent if their restrictions along `(S, T) ↦ (𝕊[S], 𝕊[T])`
are. -/
theorem equivalentFunctors_of_freeOn_tensorHom
    {F G : (condensedSpectra.{u} : SSet) ⊗ condensedSpectra.{u} ⟶ D.obj}
    (hF : ((ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet)).prod
      (ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet))).IsContinuous F)
    (hG : ((ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet)).prod
      (ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet))).IsContinuous G)
    (h : EquivalentFunctors ((freeOn.{u} ⊗ₘ freeOn.{u}) ≫ F) ((freeOn.{u} ⊗ₘ freeOn.{u}) ≫ G)) :
    EquivalentFunctors F G := by
  refine (isRestrictionEquivalence_free_tensorHom hD).equivalentFunctors hF hG ?_
  have key : (nerve LightProfinite.{u}ᵒᵖ).op ◁ free.{u} ≫ free.{u} ▷ condensedSpectra.{u} =
      ((nerve.opOpIso LightProfinite.{u}).inv ⊗ₘ (nerve.opOpIso LightProfinite.{u}).inv) ≫
        (freeOn.{u} ⊗ₘ freeOn.{u}) := by
    rw [tensorHom_comp_tensorHom, ← free_eq, tensorHom_def']
  have h' := h.comp_left
    ((nerve.opOpIso LightProfinite.{u}).inv ⊗ₘ (nerve.opOpIso LightProfinite.{u}).inv)
  rw [← Category.assoc, ← Category.assoc, ← key] at h'
  exact h'

end Uniqueness

/-! ### Fixing one factor -/

/-- The functor `N ↦ M ⊗ N`. -/
noncomputable abbrev tensorLeftFunctor (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    condensedSpectra.{u} ⟶ condensedSpectra.{u} := lift (const M) (𝟙 _) ≫ tensor.{u}

/-- The functor `M ↦ M ⊗ N`. -/
noncomputable abbrev tensorRightFunctor (N : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    condensedSpectra.{u} ⟶ condensedSpectra.{u} := lift (𝟙 _) (const N) ≫ tensor.{u}

/-- The functor `N ↦ M ⊗ N` preserves small colimits. -/
theorem preservesColimits_tensorLeftFunctor (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    PreservesColimitsOfShapes smallShape.{u, u + 1} (tensorLeftFunctor M) :=
  ((isContinuous_prod_condensedSpectra_iff _).1 isContinuous_tensor).2 M

/-- The functor `M ↦ M ⊗ N` preserves small colimits. -/
theorem preservesColimits_tensorRightFunctor (N : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    PreservesColimitsOfShapes smallShape.{u, u + 1} (tensorRightFunctor N) :=
  ((isContinuous_prod_condensedSpectra_iff _).1 isContinuous_tensor).1 N

/-- There is an equivalence `𝕊[S] ⊗ 𝕊[T] ≃ 𝕊[S × T]` natural in `T`. -/
theorem freeOn_tensorLeftFunctor (S : LightProfinite.{u}) :
    EquivalentFunctors (freeOn.{u} ≫ tensorLeftFunctor (freeObj S))
      (nerveMap (tensorLeft S) ≫ freeOn.{u}) := by
  have h := freeOn_tensor.{u}.comp_left (lift (const (nerve.objVertex S)) (𝟙 _))
  rw [← Category.assoc _ (nerve.tensor _), nerve.lift_const_tensor, lift_map_assoc,
    const_comp, Category.id_comp] at h
  rwa [comp_lift_assoc, comp_const, Category.comp_id]

/-- There is an equivalence `𝕊[S] ⊗ 𝕊[T] ≃ 𝕊[S × T]` natural in `S`. -/
theorem freeOn_tensorRightFunctor (T : LightProfinite.{u}) :
    EquivalentFunctors (freeOn.{u} ≫ tensorRightFunctor (freeObj T))
      (nerveMap (tensorRight T) ≫ freeOn.{u}) := by
  have h := freeOn_tensor.{u}.comp_left (lift (𝟙 _) (const (nerve.objVertex T)))
  rw [← Category.assoc _ (nerve.tensor _), nerve.lift_id_const_tensor, lift_map_assoc,
    const_comp, Category.id_comp] at h
  rwa [comp_lift_assoc, comp_const, Category.comp_id]

/-- **The unit.** There is a natural equivalence `𝕊[pt] ⊗ M ≃ M`. -/
theorem equivalentFunctors_unit_tensor :
    EquivalentFunctors (tensorLeftFunctor (freeObj.{u} (𝟙_ _))) (𝟙 _) := by
  refine equivalentFunctors_of_freeOn cocompleteStable_condensedSpectra
    (preservesColimits_tensorLeftFunctor _) (fun _ _ h ↦ by rwa [Category.comp_id])
    ((freeOn_tensorLeftFunctor _).trans ?_)
  rw [Category.comp_id]
  simpa using nerve.equivalentFunctors_tensorLeft_unit.comp_right freeOn.{u}

/-- **Associativity.** For a light profinite set `S` there is an equivalence
`M ⊗ (𝕊[S] ⊗ N) ≃ (M ⊗ 𝕊[S]) ⊗ N` natural in `M` and `N`. -/
theorem equivalentFunctors_tensor_assoc (S : LightProfinite.{u}) :
    EquivalentFunctors (condensedSpectra.{u} ◁ tensorLeftFunctor (freeObj S) ≫ tensor.{u})
      (tensorRightFunctor (freeObj S) ▷ condensedSpectra.{u} ≫ tensor.{u}) := by
  refine equivalentFunctors_of_freeOn_tensorHom cocompleteStable_condensedSpectra ?_ ?_ ?_
  · refine (isContinuous_prod_condensedSpectra_iff _).2 ⟨fun N ↦ ?_, fun M ↦ ?_⟩
    · rw [lift_whiskerLeft_assoc, const_comp]
      exact preservesColimits_tensorRightFunctor _
    · rw [lift_whiskerLeft_assoc, Category.id_comp]
      have : lift (const M) (tensorLeftFunctor (freeObj S)) ≫ tensor.{u} =
          tensorLeftFunctor (freeObj S) ≫ tensorLeftFunctor M := by
        rw [comp_lift_assoc, comp_const, Category.comp_id]
      rw [this]
      exact (preservesColimits_tensorLeftFunctor _).comp (preservesColimits_tensorLeftFunctor _)
  · refine (isContinuous_prod_condensedSpectra_iff _).2 ⟨fun N ↦ ?_, fun M ↦ ?_⟩
    · rw [lift_whiskerRight_assoc, Category.id_comp]
      have : lift (tensorRightFunctor (freeObj S)) (const N) ≫ tensor.{u} =
          tensorRightFunctor (freeObj S) ≫ tensorRightFunctor N := by
        rw [comp_lift_assoc, comp_const, Category.comp_id]
      rw [this]
      exact (preservesColimits_tensorRightFunctor _).comp (preservesColimits_tensorRightFunctor _)
    · rw [lift_whiskerRight_assoc, const_comp]
      exact preservesColimits_tensorLeftFunctor _
  · let N := nerve LightProfinite.{u}
    have h₁ : (freeOn.{u} ⊗ₘ freeOn.{u}) ≫ condensedSpectra.{u} ◁
        tensorLeftFunctor (freeObj S) ≫ tensor.{u} =
          N ◁ (freeOn.{u} ≫ tensorLeftFunctor (freeObj S)) ≫ freeOn.{u} ▷ _ ≫ tensor.{u} := by
      rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
    have h₂ : (freeOn.{u} ⊗ₘ freeOn.{u}) ≫
        tensorRightFunctor (freeObj S) ▷ condensedSpectra.{u} ≫ tensor.{u} =
          (freeOn.{u} ≫ tensorRightFunctor (freeObj S)) ▷ N ≫ _ ◁ freeOn.{u} ≫ tensor.{u} := by
      rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, whisker_exchange_assoc]
    have h₃ : N ◁ (nerveMap (tensorLeft S) ≫ freeOn.{u}) ≫ freeOn.{u} ▷ _ ≫ tensor.{u} =
        N ◁ nerveMap (tensorLeft S) ≫ (freeOn.{u} ⊗ₘ freeOn.{u}) ≫ tensor.{u} := by
      rw [tensorHom_def', whiskerLeft_comp, Category.assoc, Category.assoc]
    have h₄ : (nerveMap (tensorRight S) ≫ freeOn.{u}) ▷ N ≫ _ ◁ freeOn.{u} ≫ tensor.{u} =
        nerveMap (tensorRight S) ▷ N ≫ (freeOn.{u} ⊗ₘ freeOn.{u}) ≫ tensor.{u} := by
      rw [tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc]
    rw [h₁, h₂]
    refine ((freeOn_tensorLeftFunctor S).whiskerLeft_comp _).trans (.trans ?_
      ((freeOn_tensorRightFunctor S).whiskerRight_comp _).symm)
    rw [h₃, h₄]
    refine (freeOn_tensor.comp_left _).trans (.trans ?_ (freeOn_tensor.comp_left _).symm)
    simpa only [Category.assoc] using
      (nerve.equivalentFunctors_tensor_assoc S).comp_right freeOn.{u}

end LightProfinite.condensedSpectra

end
