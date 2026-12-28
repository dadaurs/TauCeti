/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Opposite
public import TauCeti.Condensed.Light.InternalHom
public import TauCeti.Condensed.Light.SolidSpectra.NullSequencesMap
public import TauCeti.Condensed.Light.SolidSpectra.TensorProduct
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.LocalObjects
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.ConvolutionFunctoriality
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctorsOp
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearUniversal
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pushforward
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom.Yoneda
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Op
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumCones

/-!
# Solid spectra and the internal Hom

Let `P` be the cofibre of the map `𝕊[∞] ⟶ 𝕊[ℕ ∪ {∞}]`, the light condensed spectrum which classifies
null sequences, and let `σ : P ⟶ P` be the map induced by the shift `n ↦ n + 1`. We show that a
light condensed spectrum `M` is solid if and only if the map
```
1 - σ* : Hom(P, M) ⟶ Hom(P, M)
```
is an equivalence, where `Hom` is the internal Hom of light condensed spectra
(`LightProfinite.condensedSpectra.isSolid_iff_isIso_internalHom`). This is the definition of
solidity in the lectures of Clausen and Scholze.

We form `P` and `1 - σ` in the opposite of light condensed spectra. There `P` is the object of null
sequences, over the point, in the functor `S ↦ 𝕊[S]`.

For the proof, suppose first that `M` is solid. Solidification inverts `1 - σ`, hence also the maps
`X ⊗ (1 - σ)` since it is compatible with tensor products. So precomposition with `X ⊗ (1 - σ)`
is an equivalence on spaces of maps to `M`. Suppose conversely that `1 - σ*` is invertible on
`Hom(P, M)`. Then it is invertible on `Hom(𝕊[T] ⊗ P, M)` for every light profinite set `T`. Hence
the functor `T ↦ Hom(𝕊[T], M)` takes solid squares to pullback squares, and by the universal
property of solid spectra the functor `Hom(-, M)` factors through solidification. So it inverts the
unit `M ⟶ M^■`, and `M` is a retract of `M^■`.

## Main definitions

* `LightProfinite.condensedSpectra.freeOp`: the functor `S ↦ 𝕊[S]` with values in the opposite of
  light condensed spectra.

## Main results

* `LightProfinite.condensedSpectra.isSolid_iff_isIso_internalHom`

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 5 and 6.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  ColimitSketch TauCeti SSet.QCat SSet.HomotopyCategory

namespace LightProfinite.condensedSpectra

/-! ### The functor `S ↦ 𝕊[S]` with values in the opposite category -/

/-- The functor `S ↦ 𝕊[S]`, from the opposite of the category of light profinite sets to the
opposite of light condensed spectra. -/
noncomputable def freeOp : nerve LightProfinite.{u}ᵒᵖ ⟶ (condensedSpectra.{u} : SSet).op :=
  opTranspose free.{u}

/-- The comparison of the nerve of the opposite category with the opposite of the nerve. -/
private noncomputable def opComparison :
    nerve LightProfinite.{u}ᵒᵖ ⟶ (nerve LightProfinite.{u}).op :=
  opTranspose (nerve.opOpIso LightProfinite.{u}).inv

private lemma freeOp_eq : freeOp.{u} = opComparison.{u} ≫ opFunctor.map freeOn.{u} := by
  rw [freeOp, opComparison, ← opTranspose_comp, freeOn, Iso.inv_hom_id_assoc]

private lemma opComparison_comp (F : LightProfinite.{u} ⥤ LightProfinite.{u}) :
    opComparison.{u} ≫ opFunctor.map (nerveMap F) = nerveMap F.op ≫ opComparison.{u} := by
  have h : (nerve.opOpIso LightProfinite.{u}).inv ≫ nerveMap F =
      opFunctor.map (nerveMap F.op) ≫ (nerve.opOpIso LightProfinite.{u}).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← nerve.opOpIso_hom_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have h' := opFunctorCompOpFunctorIso.inv.naturality (nerveMap F.op)
  rw [opComparison, ← opTranspose_comp, h, opTranspose, opTranspose, Functor.map_comp]
  exact (reassoc_of% h') _

/-- There is an equivalence `𝕊[T] ⊗ 𝕊[S] ≃ 𝕊[T × S]` natural in `S`, in the opposite of light
condensed spectra. -/
private lemma freeOp_tensorLeftFunctor (T : LightProfinite.{u}) :
    EquivalentFunctors (freeOp.{u} ≫ opFunctor.map (tensorLeftFunctor (freeObj T)))
      (nerveMap (tensorLeft T).op ≫ freeOp.{u}) := by
  have h := (EquivalentFunctors.op (freeOn_tensorLeftFunctor T)).comp_left opComparison.{u}
  rw [opFunctor.map_comp freeOn, opFunctor.map_comp (nerveMap _), ← Category.assoc,
    ← Category.assoc, ← freeOp_eq, opComparison_comp, Category.assoc, ← freeOp_eq] at h
  exact h

/-- The functor `𝕊[-]`, as a functor on the opposite category, preserves the cones of the covers. -/
lemma preservesCones_freeOp : PreservesCones coverCones freeOp.{u} :=
  (isContinuous_ofCones_iff small_of_nonempty_coverCones _).1 isUniversal_free.isContinuous

private lemma isEquivalence_map_iff {X Y : SSet.{u}} [Quasicategory Y]
    {x y : X _⦋0⦌} (e : Edge x y) (G : X ⟶ Y) :
    (e.map G).IsEquivalence ↔ IsIso ((mapHomotopyCategory G).map (homMk e)) := by
  rw [mapHomotopyCategory_map_homMk]
  exact Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _

/-! ### Compatibility with tensor products -/

/-- The functor `𝕊[T] ⊗ -` takes the map `1 - σ` over the point to the map `1 - σ` over `T`. -/
private lemma nonempty_iso_tensorLeft (T : LightProfinite.{u}) :
    Nonempty (Arrow.mk ((mapHomotopyCategory (opFunctor.map (tensorLeftFunctor (freeObj T)))).map
      (𝟙 _ - nullSequencesShift freeOp.{u} (𝟙_ LightProfinite.{u}))) ≅
        Arrow.mk (𝟙 _ - nullSequencesShift freeOp.{u} T)) := by
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_tensorLeftFunctor (freeObj T)
  obtain ⟨adj'⟩ := QCat.nonempty_adjunction_op adj
  exact nonempty_iso_map_nullSequencesShift_of_tensorLeft adj' (freeOp_tensorLeftFunctor T)

/-- If `Hom(φ, M)` is an equivalence, then so is `Hom(𝕊[T] ⊗ φ, M)`. -/
private lemma isIso_internalHomTo_map_tensorLeft {M : (condensedSpectra.{u} : SSet) _⦋0⦌}
    {Y Z : (condensedSpectra.{u} : SSet).op.HomotopyCategory} {φ : Y ⟶ Z}
    (h : IsIso ((mapHomotopyCategory (internalHomTo M)).map φ)) (T : LightProfinite.{u}) :
    IsIso ((mapHomotopyCategory (internalHomTo M)).map
      ((mapHomotopyCategory (opFunctor.map (tensorLeftFunctor (freeObj T)))).map φ)) := by
  obtain ⟨α, rfl⟩ := homMk_surjective (x := objEquiv Y) (y := objEquiv Z) φ
  refine (isEquivalence_map_iff (α.map _) _).1 ?_
  replace h := (isEquivalence_map_iff α _).2 h
  rw [isEquivalence_internalHomTo_map_iff] at h ⊢
  intro X
  have h₁ : EquivalentFunctors (tensorLeftFunctor (freeObj T) ≫ tensorLeftFunctor X)
      (tensorLeftFunctor ((tensorRightFunctor (freeObj T)).app _ X)) := by
    have := (equivalentFunctors_tensor_assoc T).comp_left (lift (const X) (𝟙 _))
    rw [lift_whiskerLeft_assoc, lift_whiskerRight_assoc, Category.id_comp, const_comp] at this
    rwa [comp_lift_assoc, comp_const, Category.comp_id]
  have h₂ := EquivalentFunctors.op h₁
  rw [Functor.map_comp] at h₂
  exact (h₂.isEquivalenceFrom_map_iff α _).2 (h _)

/-- Solidification is compatible with tensor products. -/
private lemma exists_equivalentFunctors_tensorLeft_solidification
    (X : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    ∃ G : (solidSpectra.{u} : SSet) ⟶ solidSpectra.{u}, EquivalentFunctors
      (tensorLeftFunctor X ≫ solidSpectra.solidification.{u}.hom)
        (solidSpectra.solidification.{u}.hom ≫ G) := by
  obtain ⟨t, ht, h₁, h₂⟩ := exists_eq_tensor.{u}
  obtain ⟨t', ht', h₁'⟩ := solidSpectra.exists_tensor.{u} (Fin 2)
  let L := solidSpectra.solidification.{u}.hom
  have h := (solidSpectra.equivalentFunctors_solidification ht h₁ ht' h₁').comp_left
    (lift (const X) (𝟙 _) ≫ (piObj.finTwoIso fun _ ↦ (condensedSpectra.{u} : SSet)).hom)
  have h₃ : (piObj.finTwoIso fun _ ↦ (condensedSpectra.{u} : SSet)).hom ≫
      piObj.map (fun _ : Fin 2 ↦ L) =
        (L ⊗ₘ L) ≫ (piObj.finTwoIso fun _ ↦ (solidSpectra.{u} : SSet)).hom :=
    piObj.hom_ext fun j ↦ by fin_cases j <;> rfl
  have h₄ : lift (const X) (𝟙 _) ≫ (L ⊗ₘ L) = L ≫ lift (const (L.app _ X)) (𝟙 _) := by
    rw [lift_map, const_comp, Category.id_comp, comp_lift, comp_const, Category.comp_id]
  refine ⟨lift (const (L.app _ X)) (𝟙 _) ≫
    (piObj.finTwoIso fun _ ↦ (solidSpectra.{u} : SSet)).hom ≫ t', ?_⟩
  have h₅ : tensorLeftFunctor X ≫ L = (lift (const X) (𝟙 _) ≫
      (piObj.finTwoIso fun _ ↦ (condensedSpectra.{u} : SSet)).hom) ≫ t ≫ L := by
    rw [tensorLeftFunctor, h₂, Category.assoc, Category.assoc, Category.assoc]
  have h₆ : L ≫ lift (const (L.app _ X)) (𝟙 _) ≫
      (piObj.finTwoIso fun _ ↦ (solidSpectra.{u} : SSet)).hom ≫ t' = (lift (const X) (𝟙 _) ≫
        (piObj.finTwoIso fun _ ↦ (condensedSpectra.{u} : SSet)).hom) ≫
          piObj.map (fun _ : Fin 2 ↦ L) ≫ t' := by
    rw [← Category.assoc, ← h₄, Category.assoc, Category.assoc, ← Category.assoc _ _ t', ← h₃,
      Category.assoc]
  rw [h₅, h₆]
  exact h

/-! ### Solid spectra see `1 - σ` as an equivalence -/

/-- Solidification inverts the map `1 - σ`. -/
private lemma isIso_map_solidification :
    IsIso ((mapHomotopyCategory (opFunctor.map solidSpectra.solidification.{u}.hom)).map
      (𝟙 _ - nullSequencesShift freeOp.{u} (𝟙_ LightProfinite.{u}))) := by
  obtain ⟨adj⟩ := QCat.nonempty_adjunction_op solidSpectra.solidificationAdjunction.{u}
  have h := (isContinuous_ofCones_iff solidSpectra.small_of_nonempty_solidCoverCones _).1
    solidSpectra.isUniversal_free.{u}.isContinuous
  have h' := (preservesCones_sup_iff _ _ _).1 h
  have h'' : opTranspose solidSpectra.free.{u} =
      freeOp.{u} ≫ opFunctor.map solidSpectra.solidification.{u}.hom := opTranspose_comp _ _
  rw [h''] at h'
  obtain ⟨i⟩ := nonempty_iso_map_nullSequencesShift_of_comp adj (M := freeOp.{u})
    (.refl _) (𝟙_ LightProfinite.{u})
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff i).2
    ((preservesCones_solidCones_iff_isIso h'.1).1 h'.2 _)

/-- If `M` is solid, then `Hom(-, M)` inverts the maps which are inverted by solidification. -/
theorem IsSolid.isIso_map_internalHomTo {M : (condensedSpectra.{u} : SSet) _⦋0⦌} (hM : IsSolid M)
    {X Y : (condensedSpectra.{u} : SSet).op.HomotopyCategory} (φ : X ⟶ Y)
    (h : IsIso ((mapHomotopyCategory (opFunctor.map solidSpectra.solidification.{u}.hom)).map φ)) :
    IsIso ((mapHomotopyCategory (internalHomTo M)).map φ) := by
  obtain ⟨α, rfl⟩ := homMk_surjective (x := objEquiv X) (y := objEquiv Y) φ
  refine (isEquivalence_map_iff α _).1 ?_
  rw [isEquivalence_internalHomTo_map_iff]
  intro X
  obtain ⟨adj⟩ := QCat.nonempty_adjunction_op solidSpectra.solidificationAdjunction.{u}
  obtain ⟨G, hG⟩ := exists_equivalentFunctors_tensorLeft_solidification X
  refine (Edge.isEquivalenceFrom_iff_of_adjunction adj _
    ((solidSpectra.{u} : SSet).opObjEquiv.symm ⟨M, (solidSpectra.mem_iff M).2 hM⟩)).2
      (Edge.IsEquivalence.isEquivalenceFrom ?_ _)
  have h₁ := EquivalentFunctors.op hG
  rw [opFunctor.map_comp (tensorLeftFunctor X), opFunctor.map_comp] at h₁
  have h₂ := (isEquivalence_map_iff α _).2 h
  have h₃ := (isEquivalence_map_iff α _).2 ((h₁.isIso_mapHomotopyCategory_map_iff (homMk α)).2
    ((isEquivalence_map_iff α _).1 (h₂.map (opFunctor.map G))))
  exact h₃

/-! ### If `1 - σ*` is invertible, then `Hom(-, M)` factors through solidification -/

section Converse

variable {M : (condensedSpectra.{u} : SSet) _⦋0⦌}

/-- The functor `Hom(-, M)` with values in the opposite of light condensed spectra. -/
private noncomputable abbrev homOp (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    condensedSpectra.{u} ⟶ (condensedSpectra.{u} : SSet).op := opTranspose (internalHomTo M)

/-- The functor `Hom(-, M)` takes small colimits to limits. -/
private lemma preservesColimits_homOp :
    PreservesColimitsOfShapes smallShape.{u, u + 1} (homOp M) := by
  obtain ⟨L, ⟨adj⟩⟩ := exists_adjunction_internalHomTo M
  obtain ⟨adj'⟩ := QCat.nonempty_adjunction_op adj
  have h : PreservesColimitsOfShapes smallShape.{u, u + 1} (opFunctor.map (internalHomTo M)) :=
    (preservesColimitsOfShapes_smallShape_iff _).2 adj'.leftAdjoint_preservesColimits.{u, u + 1}
  have h' := (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms (X := qCat.{u})
    (Y := QCat.opposite (QCat.opposite qCat.{u}))
    (p := ObjectProperty.homMk (opFunctorCompOpFunctorIso.app (condensedSpectra.{u} : SSet)).inv)
    (MorphismProperty.rlp_of_isIso _
      (opFunctorCompOpFunctorIso.app (condensedSpectra.{u} : SSet)).inv)).preservesColimitsOfShapes
        smallShape.{u, u + 1}
  exact h'.comp h

private lemma free_comp_homOp :
    free.{u} ≫ homOp M = opFunctor.map (freeOp.{u} ≫ internalHomTo M) := by
  let e := opFunctorCompOpFunctorIso.app (condensedSpectra.{u} : SSet)
  have h : opFunctor.map freeOp.{u} ≫ e.hom = free.{u} := map_opTranspose free.{u}
  have h' : homOp M = e.inv ≫ opFunctor.map (internalHomTo M) := rfl
  rw [h', ← h, Category.assoc, Iso.hom_inv_id_assoc, opFunctor.map_comp freeOp]

/-- If `1 - σ*` is invertible on `Hom(P, M)`, then `T ↦ Hom(𝕊[T], M)` preserves the cones which
define solid spectra. -/
private lemma preservesCones_freeOp_comp
    (h : IsIso ((mapHomotopyCategory (internalHomTo M)).map
      (𝟙 _ - nullSequencesShift freeOp.{u} (𝟙_ LightProfinite.{u})))) :
    PreservesCones solidCoverCones (freeOp.{u} ≫ internalHomTo M) := by
  have h₁ : PreservesCones coverCones (freeOp.{u} ≫ internalHomTo M) := by
    rw [← isContinuous_ofCones_map_iff small_of_nonempty_coverCones, ← free_comp_homOp]
    exact isUniversal_free.isContinuous.comp preservesColimits_homOp
  refine (preservesCones_sup_iff _ _ _).2
    ⟨h₁, (preservesCones_solidCones_iff_isIso h₁).2 fun T ↦ ?_⟩
  obtain ⟨L, ⟨adj⟩⟩ := exists_adjunction_internalHomTo M
  obtain ⟨i⟩ := nonempty_iso_map_nullSequencesShift_of_comp adj (M := freeOp.{u}) (.refl _) T
  obtain ⟨j⟩ := nonempty_iso_tensorLeft.{u} T
  refine ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff i).1 ?_
  refine ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    ((mapHomotopyCategory (internalHomTo M)).mapArrow.mapIso j)).1 ?_
  exact isIso_internalHomTo_map_tensorLeft h T

/-- If `1 - σ*` is invertible on `Hom(P, M)`, then `Hom(-, M)` factors through solidification. -/
private lemma exists_equivalentFunctors_homOp
    (h : IsIso ((mapHomotopyCategory (internalHomTo M)).map
      (𝟙 _ - nullSequencesShift freeOp.{u} (𝟙_ LightProfinite.{u})))) :
    ∃ G : (solidSpectra.{u} : SSet) ⟶ (condensedSpectra.{u} : SSet).op,
      EquivalentFunctors (solidSpectra.solidification.{u}.hom ≫ G) (homOp M) := by
  have hD : cocompleteStable.{u} (QCat.opposite qCat.{u}) :=
    have : (condensedSpectra.{u} : SSet).IsLocallySmall := cocompleteStable_condensedSpectra.2.2
    have : (condensedSpectra.{u} : SSet).HasLimitsOfSize.{u, u + 1} :=
      IsPresentable.hasLimitsOfSize.{u, u + 1} _
    ⟨IsStable.op, hasColimitsOfSize_op.{u, u + 1}, isLocallySmall_op⟩
  have h₁ : (ofCones.{u} solidCoverCones.{u}).IsContinuous (free.{u} ≫ homOp M) :=
    (congrArg (ofCones.{u} solidCoverCones.{u}).IsContinuous free_comp_homOp).mpr
      ((isContinuous_ofCones_map_iff solidSpectra.small_of_nonempty_solidCoverCones _).2
        (preservesCones_freeOp_comp h))
  obtain ⟨G, hG, hG'⟩ := (solidSpectra.isUniversal_free.{u}.isRestrictionEquivalence
    hD).exists_equivalentFunctors h₁
  refine ⟨G, (isUniversal_free.isRestrictionEquivalence hD).equivalentFunctors
    (solidSpectra.preservesColimitsOfShapes_solidification.comp hG) preservesColimits_homOp ?_⟩
  exact (EquivalentFunctors.of_eq (Category.assoc _ _ _).symm).trans hG'

/-- The class of solid spectra is invariant under equivalences. -/
lemma isSolid_of_iso {M N : (condensedSpectra.{u} : SSet) _⦋0⦌}
    (i : HomotopyCategory.mk M ≅ HomotopyCategory.mk N) (hM : IsSolid M) : IsSolid N := by
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 ⟨i⟩
  rw [isSolid_iff] at hM ⊢
  exact PreservesCones.of_isEquivalence (e.map (condensedObjects spectra.{u}).ι) (he.map _) hM

/-- If `Hom(-, M)` factors through solidification, then `M` is solid. -/
private lemma isSolid_of_equivalentFunctors {G : (solidSpectra.{u} : SSet) ⟶
    (condensedSpectra.{u} : SSet).op}
    (h : EquivalentFunctors (solidSpectra.solidification.{u}.hom ≫ G) (homOp M)) : IsSolid M := by
  let adj := solidSpectra.solidificationAdjunction.{u}
  have : IsFullyFaithful (ObjectProperty.homMk solidSpectra.{u}.ι :
      (⟨solidSpectra.{u}, inferInstance⟩ : QCat.{u + 1}) ⟶ qCat.{u}).hom :=
    inferInstanceAs (IsFullyFaithful solidSpectra.{u}.ι)
  obtain ⟨η, hη⟩ := homMk_surjective (x := M)
    (y := solidSpectra.{u}.ι.app _ (solidSpectra.solidification.{u}.hom.app _ M))
    (adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk M))
  -- The functor `Hom(-, M)` inverts the unit `η : M ⟶ M^■`.
  have h₁ : (η.map solidSpectra.solidification.{u}.hom).IsEquivalence :=
    (Edge.mem_invertedEdges_iff η _).1 (adj.unit_mem_invertedEdges M η hη.symm)
  have h₂ : (η.map (homOp M)).IsEquivalence :=
    (isEquivalence_map_iff η _).2 ((h.isIso_mapHomotopyCategory_map_iff _).1
      ((isEquivalence_map_iff η _).1 (h₁.map G)))
  have h₃ : ((Edge.opEquiv η).map (internalHomTo M)).IsEquivalence := by
    rw [← Edge.isEquivalence_opEquiv_iff]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h₂
    rw [Edge.map_edge, Edge.opEquiv_edge, Edge.map_edge, Edge.opEquiv_edge]
    rfl
  -- Hence precomposition with `𝕊[pt] ⊗ η` is an equivalence on maps to `M`.
  have h₄ := (isEquivalence_internalHomTo_map_iff M _).1 h₃ (freeObj (𝟙_ _))
  have h₅ := EquivalentFunctors.op equivalentFunctors_unit_tensor.{u}
  rw [h₅.isEquivalenceFrom_map_iff, opFunctor.map_id,
    Edge.isEquivalenceFrom_iff_of_edge_eq (e' := Edge.opEquiv η) (by rw [Edge.map_edge]; rfl)] at h₄
  -- So `η` has a retraction.
  obtain ⟨g, hg⟩ := h₄.bijective_comp_homMk.2 (𝟙 _)
  obtain ⟨r, rfl⟩ := homMk_surjective g
  have h₆ : homMk (Edge.opEquiv (.id M)) = 𝟙 _ :=
    (congrArg homMk (Edge.ext (by rw [Edge.opEquiv_edge]; simp))).trans (homMk_id _)
  obtain ⟨s⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (hg.trans h₆.symm)
  obtain ⟨r, rfl⟩ := Edge.opEquiv.surjective r
  have h₇ : homMk η ≫ homMk r = 𝟙 _ :=
    (homMk_comp_homMk (Edge.CompStruct.opEquiv.symm s)).trans (homMk_id _)
  obtain ⟨N, ⟨i⟩⟩ := (adj.isLocalObject_iff_mem_essImage M).1
    ((adj.isLocalObject_iff_unit_splits M).2 ⟨homMk r, hη ▸ h₇⟩)
  exact isSolid_of_iso i ((solidSpectra.mem_iff _).1 (objEquiv N).property)

end Converse

/-- **Solidity in terms of the internal Hom.** Let `P` be the cofibre of `𝕊[∞] ⟶ 𝕊[ℕ ∪ {∞}]`,
with the endomorphism `σ` induced by the shift, both formed in the opposite of light condensed
spectra. A light condensed spectrum `M` is solid if and only if the endomorphism `1 - σ*` of the
internal Hom `Hom(P, M)` is invertible. -/
theorem isSolid_iff_isIso_internalHom (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    IsSolid M ↔ IsIso ((mapHomotopyCategory (internalHomTo M)).map
      (𝟙 _ - nullSequencesShift freeOp.{u} (𝟙_ LightProfinite.{u}))) := by
  refine ⟨fun hM ↦ hM.isIso_map_internalHomTo _ isIso_map_solidification, fun h ↦ ?_⟩
  obtain ⟨G, hG⟩ := exists_equivalentFunctors_homOp h
  exact isSolid_of_equivalentFunctors hG

end LightProfinite.condensedSpectra

end
