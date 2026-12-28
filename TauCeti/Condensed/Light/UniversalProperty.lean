/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Opposite
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Universal
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.CocompleteStable
public import TauCeti.Condensed.Light.Spectra
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.OppositeProduct
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Point
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.ConePresentation
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumSketch
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.SmallInner
import TauCeti.Condensed.Light.Presentable

/-!
# The universal property of light condensed spectra

We show that the quasicategory `Cond(Sp)` of light condensed spectra is the free stable
quasicategory with small colimits on the category of light profinite sets, subject to the relations
that finite disjoint unions are coproducts and that the cocones of light profinite hypercovers are
colimit cocones. More precisely, there is a functor `S ↦ 𝕊[S]` from light profinite sets to
`Cond(Sp)` such that restriction along it is an equivalence from the functors `Cond(Sp) ⟶ D` which
preserve small colimits to the functors from light profinite sets to `D` which satisfy these
relations, for all locally small stable quasicategories `D` with small colimits.

For the proof, light condensed spectra are the functors from `Δ[1] ⊗ staircase ⊗ LightProfiniteᵒᵖ`
to spaces which preserve the cones that define spectrum objects and the cones that define light
condensed objects. So `Cond(Sp)` is generated under colimits by the opposite of this product, with
the corresponding relations. For stable targets the first two factors can be omitted, since a
functor which satisfies their relations is determined by one value.

## Main results

* `LightProfinite.condensedSpectra.exists_isUniversal`: the universal property of `Cond(Sp)`.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 2 and 3.
* J. Lurie, *Higher Algebra*, Corollary 1.4.4.5 and §4.8.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  MorphismProperty SSet ColimitSketch

namespace LightProfinite.condensedSpectra

/-- The cones which define light condensed objects have small shapes. -/
lemma small_of_nonempty_coverCones ⦃T : SSet.{u + 1}⦄ (q : T ⟶ nerve LightProfinite.{u}ᵒᵖ)
    (h : (coverCones q).Nonempty) : Small.{u} (Σ n : ℕ, T _⦋n⦌) := by
  obtain ⟨J, _, _, hJ⟩ := exists_shapes_coverCones.{u}
  obtain ⟨e, he⟩ := h
  obtain ⟨i, ⟨t⟩⟩ := hJ q e he
  exact small_map (Equiv.sigmaCongrRight fun n ↦ (t.app (op ⦋n⦌)).toEquiv)

/-- Light condensed spectra as functors which preserve cones, with values in spaces. -/
private lemma nonempty_iso_conePreserving : Nonempty
    ((conePreserving (spectrumCones.{u + 1}.prod coverCones.{u}) smallSpaces.{u} : SSet) ≅
      condensedSpectra.{u}) := by
  have hC : HasColimitsOfShapes smallShape.{u, u + 1} smallSpaces.{u}.op :=
    hasColimitsOfShapes_smallShape_iff.2 inferInstance
  obtain ⟨e₁⟩ := conePreserving.nonempty_iso_prod small_of_nonempty_spectrumCones.{u}
    small_of_nonempty_coverCones hC
  obtain ⟨x, hx⟩ := HasLimitsOfSize.exists_isTerminalVertex.{u, u + 1} (C := smallSpaces.{u})
  obtain ⟨e₂, -⟩ := spectrumObjects.exists_iso_spectrumCones hx fun p ↦
    HasLimitsOfSize.exists_isLimit_of_small.{u, u + 1} p
  obtain ⟨e₃⟩ := conePreserving.nonempty_iso_of_iso (W₁ := coverCones.{u}) e₂
  exact ⟨e₁ ≪≫ e₃.symm⟩

/-- The shapes of the cones in the product. -/
private lemma exists_shapes : ∃ (J : Bool ⊕ Option ℕ → SSet.{u + 1})
    (_ : ∀ i, (J i).Quasicategory) (_ : ∀ i, Small.{u} (Σ n : ℕ, (J i) _⦋n⦌)),
      ∀ ⦃T : SSet.{u + 1}⦄ (q : T ⟶ (Δ[1] ⊗ staircase) ⊗ nerve LightProfinite.{u}ᵒᵖ),
        ∀ e ∈ spectrumCones.prod coverCones q, ∃ i, Nonempty (T ≅ J i) := by
  obtain ⟨J, _, _, hJ⟩ := exists_shapes_coverCones.{u}
  refine ⟨Sum.elim (Bool.rec emptyShape Λ[2, 2]) J, ?_, ?_, ?_⟩
  · rintro ((_ | _) | i) <;> dsimp <;> infer_instance
  · rintro ((_ | _) | i) <;> dsimp <;> infer_instance
  · rintro T q e (⟨q', e', he, -⟩ | ⟨q', e', he, -⟩)
    · obtain h | h := nonempty_iso_of_mem_spectrumCones q' e' he
      exacts [⟨.inl false, h⟩, ⟨.inl true, h⟩]
    · obtain ⟨i, h⟩ := hJ q' e' he
      exact ⟨.inr i, h⟩

private lemma exists_small : ∃ (A : SSet.{u + 1}) (_ : A.Quasicategory)
    (_ : Small.{u} (Σ n : ℕ, A _⦋n⦌))
      (k : (Δ[1] ⊗ staircase) ⊗ nerve LightProfinite.{u}ᵒᵖ ⟶ A),
        IsWeakCategoricalEquivalence k := by
  obtain ⟨A, _, _, k, hk⟩ := exists_small_isWeakCategoricalEquivalence.{u}
  have : Small.{u} (Σ n : ℕ, ((Δ[1] ⊗ staircase) ⊗ A : SSet.{u + 1}) _⦋n⦌) := by
    have := small_sigma_stdSimplex.{u, u + 1} 1
    have := small_sigma_tensorObj.{u} (X := (Δ[1] : SSet.{u + 1})) (Y := staircase)
    exact small_sigma_tensorObj.{u}
  obtain ⟨B, _, _, i, hi⟩ := exists_small_innerAnodyneExtensions.{u, u + 1}
    ((Δ[1] ⊗ staircase) ⊗ A : SSet.{u + 1})
  exact ⟨B, inferInstance, inferInstance, _,
    (hk.whiskerLeft _).comp (isWeakCategoricalEquivalence_of_innerAnodyneExtensions hi)⟩

/-- Light condensed spectra form a locally small stable quasicategory with small colimits. -/
theorem cocompleteStable_condensedSpectra :
    cocompleteStable.{u} ⟨condensedSpectra.{u}, inferInstance⟩ :=
  ⟨isStable, inferInstance, IsAccessible.isLocallySmall.{u} _⟩

/-- **The universal property of light condensed spectra.** There is a functor `S ↦ 𝕊[S]` from light
profinite sets to light condensed spectra which is universal among the functors to locally small
stable quasicategories with small colimits that take finite disjoint unions to coproducts and
light profinite hypercovers to colimit cocones. -/
theorem exists_isUniversal :
    ∃ m : (nerve LightProfinite.{u}ᵒᵖ).op ⟶ condensedSpectra.{u},
      IsUniversal (X := ofCones.{u} coverCones.{u}) cocompleteStable.{u} m := by
  obtain ⟨A, _, _, k, hk⟩ := exists_small.{u}
  obtain ⟨J, _, _, hJ⟩ := exists_shapes.{u}
  obtain ⟨m, hm⟩ := conePreserving.exists_isUniversal J hJ hk (Q := cocompleteStable.{u})
    (fun D hD ↦ hD.2.1) fun D hD ↦ hD.2.2
  obtain ⟨e⟩ := nonempty_iso_conePreserving.{u}
  have hm' := hm.comp (B := ⟨conePreserving _ _, inferInstance⟩)
    (B' := ⟨condensedSpectra.{u}, inferInstance⟩) (e := ObjectProperty.homMk e.hom)
    (IsCatEquiv.of_rlp (rlp_of_isIso _ e.hom))
  have hi (D : QCat.{u + 1}) (hD : cocompleteStable.{u} D) := by
    have hX : cocompleteStable.{u}
        ⟨(ofCones.{u} coverCones.{u}).functors D.obj, inferInstance⟩ := by
      obtain ⟨A, _, _, k, hk⟩ := exists_small_isWeakCategoricalEquivalence.{u}
      exact cocompleteStable_functors_ofCones hk small_of_nonempty_coverCones hD
    have := hX.1
    exact isRestrictionEquivalence_opInclusion small_of_nonempty_spectrumCones.{u}
      small_of_nonempty_coverCones (hasColimitsOfShapes_smallShape_iff.2 hD.2.1) _
      (rlp_evalAt_ofCones_spectrumCones ((ofCones.{u} coverCones.{u}).functors D.obj))
  exact ⟨_, .of_isRestrictionEquivalence
    ((hi _ cocompleteStable_condensedSpectra).choose _ hm'.isContinuous) fun D hD ↦
      (hi D hD).comp (hm'.isRestrictionEquivalence hD)⟩

end LightProfinite.condensedSpectra
