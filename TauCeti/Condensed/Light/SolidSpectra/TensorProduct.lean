/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.SolidSpectra.Basic
public import TauCeti.Condensed.Light.TensorProduct
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.ConvolutionFunctoriality

/-!
# The tensor product of solid spectra

Let `Solid` be the quasicategory of solid spectra, and let `S ↦ 𝕊■[S]` be its universal functor from
light profinite sets. We show that `Solid` is a commutative algebra in the `∞`-operad of locally
small stable quasicategories with small colimits, with functors of several variables which preserve
small colimits in each variable. The operations are determined by the equivalences
`𝕊■[S] ⊗ 𝕊■[T] ≃ 𝕊■[S × T]`, and the unit is `𝕊■[pt]`. This is the solid tensor product `⊗■`.

Solidification is compatible with tensor products: there are natural equivalences
`(⨂ i, M i)^■ ≃ ⨂■ i, (M i)^■` for finite families of light condensed spectra. In particular the
solid tensor product of solid spectra is the solidification of their tensor product as light
condensed spectra.

The construction uses that products with light profinite sets preserve solid squares
(`LightProfinite.IsSolidSquare.partialProduct`), and the universal property of `Solid`.

## Main results

* `LightProfinite.solidSpectra.exists_tensor`: the solid tensor products of finite families.
* `LightProfinite.solidSpectra.nonempty_iso_tensor`: the solid tensor product of the objects
  `𝕊■[T i]` is `𝕊■[∏ i, T i]`.
* `LightProfinite.solidSpectra.equivalentFunctors_solidification`: solidification is compatible
  with tensor products.
* `LightProfinite.solidSpectra.equivalentFunctors_tensor`: the solid tensor product of solid spectra
  is the solidification of the tensor product.
* `LightProfinite.solidSpectra.exists_commAlgebra`: the commutative algebra structure.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 5 and 6.
* J. Lurie, *Higher Algebra*, Proposition 2.2.1.9, §4.8.1 and §4.8.2.
-/

public section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SimplicialNerve SSet ColimitSketch
  MultilinearOperators HomotopyCategory IsMultilinearMonoid TauCeti

namespace LightProfinite.solidSpectra

open condensedSpectra (vertex)

attribute [local instance] uliftCategory

/-- Products with light profinite sets preserve the cones that define solid spectra. -/
theorem exists_solidCoverCones_partialProduct {S : Type} [Finite S] [DecidableEq S]
    (R : S → LightProfinite.{u}) (i : S) ⦃J : SSet.{u + 1}⦄ (q : J ⟶ nerve LightProfinite.{u}ᵒᵖ) :
    ∀ e ∈ solidCoverCones q, ∃ q' : J ⟶ nerve LightProfinite.{u}ᵒᵖ, ∃ e' ∈ solidCoverCones q',
      (slice.objEquiv e').val =
        (slice.objEquiv e).val ≫ nerveMap (partialProduct R i).op := by
  rintro e (h | h)
  · obtain ⟨q', e', he, h⟩ := exists_coverCones_partialProduct R i q e h
    exact ⟨q', e', .inl he, h⟩
  · obtain ⟨q', e', he, h⟩ := exists_solidCones_partialProduct R i q e h
    exact ⟨q', e', .inr he, h⟩

private lemma hasColimits (D : QCat.{u + 1}) (hD : cocompleteStable.{u} D) :
    HasColimitsOfShapes smallShape.{u, u + 1} D.obj :=
  hasColimitsOfShapes_smallShape_iff.2 hD.2.1

/-- For a locally small stable quasicategory `D` with small colimits, the functors from light
profinite sets to `D` which take finite disjoint unions to coproducts, hypercovers to colimit
cocones and solid squares to pushout squares form such a quasicategory. -/
lemma cocompleteStable_functors_solidCoverCones (D : QCat.{u + 1}) (hD : cocompleteStable.{u} D) :
    cocompleteStable.{u} ⟨(ofCones.{u} solidCoverCones.{u}).functors D.obj, inferInstance⟩ := by
  obtain ⟨A, _, _, k, hk⟩ := exists_small_isWeakCategoricalEquivalence.{u}
  exact cocompleteStable_functors_ofCones hk small_of_nonempty_solidCoverCones hD

/-- Solid spectra form a locally small stable quasicategory with small colimits. -/
theorem carrierClass_solidSpectra :
    QCat.carrierClass cocompleteStable.{u} (solidSpectra.{u} : SSet) :=
  ⟨inferInstance, cocompleteStable_solidSpectra⟩

/-- **Tensor products of solid spectra.** For each finite set `S` there is a functor
`⨂ : Solid ^ S ⟶ Solid` which preserves small colimits in each variable, with a natural
equivalence `⨂ i, 𝕊■[T i] ≃ 𝕊■[∏ i, T i]` for light profinite sets `T i`. -/
theorem exists_tensor (S : Type) [Finite S] :
    ∃ T : (piObj fun _ : S ↦ (solidSpectra.{u} : SSet)) ⟶ solidSpectra.{u},
      (ColimitSketch.pi fun _ : S ↦
        .ofSSet smallShape.{u, u + 1} (solidSpectra.{u} : SSet)).IsContinuous T ∧
      EquivalentFunctors (piObj.map (fun _ : S ↦ free.{u}) ≫ T)
        (nerveProductOp LightProfinite.{u} S ≫ free.{u}) := by
  classical
  exact isUniversal_free.exists_tensor cocompleteStable_solidSpectra
    cocompleteStable_iff_of_isCategoricalEquivalence hasColimits
      cocompleteStable_functors_solidCoverCones
      exists_solidCoverCones_partialProduct

variable {S : Type} [Finite S]

/-- Solidification preserves small colimits. -/
theorem preservesColimitsOfShapes_solidification :
    PreservesColimitsOfShapes smallShape.{u, u + 1} solidification.{u}.hom :=
  (preservesColimitsOfShapes_smallShape_iff _).2
    solidificationAdjunction.leftAdjoint_preservesColimits

/-- **Solidification is compatible with tensor products.** Let `t` be a tensor product of families
of light condensed spectra indexed by a finite set, and let `t'` be a tensor product of families of
solid spectra. Then `(⨂ i, M i)^■ ≃ ⨂■ i, (M i)^■`, naturally in the light condensed spectra
`M i`. -/
theorem equivalentFunctors_solidification
    {t : (piObj fun _ : S ↦ (condensedSpectra.{u} : SSet)) ⟶ condensedSpectra.{u}}
    (ht : (ColimitSketch.pi fun _ : S ↦
      .ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet)).IsContinuous t)
    (h : EquivalentFunctors (piObj.map (fun _ : S ↦ condensedSpectra.free.{u}) ≫ t)
      (nerveProductOp LightProfinite.{u} S ≫ condensedSpectra.free.{u}))
    {t' : (piObj fun _ : S ↦ (solidSpectra.{u} : SSet)) ⟶ solidSpectra.{u}}
    (ht' : (ColimitSketch.pi fun _ : S ↦
      .ofSSet smallShape.{u, u + 1} (solidSpectra.{u} : SSet)).IsContinuous t')
    (h' : EquivalentFunctors (piObj.map (fun _ : S ↦ free.{u}) ≫ t')
      (nerveProductOp LightProfinite.{u} S ≫ free.{u})) :
    EquivalentFunctors (t ≫ solidification.{u}.hom)
      (piObj.map (fun _ : S ↦ solidification.{u}.hom) ≫ t') :=
  condensedSpectra.isUniversal_free.equivalentFunctors_tensor cocompleteStable_solidSpectra
    cocompleteStable_iff_of_isCategoricalEquivalence hasColimits
      condensedSpectra.cocompleteStable_functors_coverCones
        preservesColimitsOfShapes_solidification ht ht' h h'

/-- **The solid tensor product is the solidification of the tensor product.** For solid spectra
`M i` there is a natural equivalence `⨂■ i, M i ≃ (⨂ i, M i)^■`. -/
theorem equivalentFunctors_tensor
    {t : (piObj fun _ : S ↦ (condensedSpectra.{u} : SSet)) ⟶ condensedSpectra.{u}}
    (ht : (ColimitSketch.pi fun _ : S ↦
      .ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet)).IsContinuous t)
    (h : EquivalentFunctors (piObj.map (fun _ : S ↦ condensedSpectra.free.{u}) ≫ t)
      (nerveProductOp LightProfinite.{u} S ≫ condensedSpectra.free.{u}))
    {t' : (piObj fun _ : S ↦ (solidSpectra.{u} : SSet)) ⟶ solidSpectra.{u}}
    (ht' : (ColimitSketch.pi fun _ : S ↦
      .ofSSet smallShape.{u, u + 1} (solidSpectra.{u} : SSet)).IsContinuous t')
    (h' : EquivalentFunctors (piObj.map (fun _ : S ↦ free.{u}) ≫ t')
      (nerveProductOp LightProfinite.{u} S ≫ free.{u})) :
    EquivalentFunctors t'
      (piObj.map (fun _ : S ↦ solidSpectra.{u}.ι) ≫ t ≫ solidification.{u}.hom) := by
  refine .trans (.of_eq ?_) ((equivalentFunctors_solidification ht h ht' h').symm.comp_left
    (piObj.map fun _ : S ↦ solidSpectra.{u}.ι))
  have e : piObj.map (fun _ : S ↦ solidSpectra.{u}.ι) ≫
      piObj.map (fun _ : S ↦ solidification.{u}.hom) = 𝟙 _ :=
    piObj.hom_ext fun j ↦
      congrArg (piObj.proj (fun _ : S ↦ (solidSpectra.{u} : SSet)) j ≫ ·) ι_solidification
  rw [reassoc_of% e]

/-- **Tensor products of free objects.** The tensor product of the objects `𝕊■[T i]` is
equivalent to `𝕊■[∏ i, T i]`. For the empty family, this says that the unit is `𝕊■[pt]`. -/
theorem nonempty_iso_tensor {S : Type} [Finite S]
    {t : (piObj fun _ : S ↦ (solidSpectra.{u} : SSet)) ⟶ solidSpectra.{u}}
    (ht : EquivalentFunctors (piObj.map (fun _ : S ↦ free.{u}) ≫ t)
      (nerveProductOp LightProfinite.{u} S ≫ free.{u})) (T : S → LightProfinite.{u}) :
    Nonempty (HomotopyCategory.mk (t.app _ fun i ↦ free.app _ (vertex (T i))) ≅
      HomotopyCategory.mk (free.app _ (vertex (∏ᶜ T)))) := by
  have h := ht.nonempty_iso_app fun i ↦ vertex (T i)
  rw [vertex, ← nerveProductOp_app_vertex]
  exact h

/-- **The symmetric monoidal structure on solid spectra.** The quasicategory `Solid` is
a commutative algebra in the `∞`-operad of locally small stable quasicategories with small colimits
and functors which preserve small colimits in each variable. More precisely, there are such an
algebra `R` and equivalences `e n` from the sequence `(Solid, …, Solid)` to `R⟨n⟩` over the
identity of `⟨n⟩`. Under these equivalences, the operation of `R` given by a map `β` of finite
pointed sets is each morphism over `β` whose components `T` satisfy
`T (𝕊■[S i])_i ≃ 𝕊■[∏ i, S i]`, naturally in the light profinite sets `S i`. In particular the unit
is `𝕊■[pt]` and the product satisfies `𝕊■[S] ⊗ 𝕊■[T] ≃ 𝕊■[S × T]`. -/
theorem exists_commAlgebra :
    ∃ (R : (InfinityOperad.commAlgebras (projection (toFinPointed smallShape.{u, u + 1}
        (QCat.carrierClass cocompleteStable.{u}))) : SSet) _⦋0⦌)
      (e : ∀ n : FinPointed.{u + 2}, Edge
        ((vertexEquiv _).symm (constantSequence smallShape.{u, u + 1}
          carrierClass_solidSpectra.{u} (.mk n.len)))
        ((ihomOver.obj₀Equiv R.val).val.app _ (nerveEquiv.symm n))),
      (∀ n, (e n).IsEquivalence) ∧
      (∀ n, ((e n).map (projection (toFinPointed smallShape.{u, u + 1}
        (QCat.carrierClass cocompleteStable.{u})))).edge =
          (nerve.edgeMk (𝟙 (FinPointed.mk.{u + 2} n.len))).edge) ∧
      ∀ ⦃a b : FinPointed.{u + 2}⦄ (β : a ⟶ b)
        (g : constantSequence smallShape.{u, u + 1} carrierClass_solidSpectra.{u}
            (.mk a.len) ⟶
          constantSequence smallShape.{u, u + 1} carrierClass_solidSpectra.{u} (.mk b.len)),
        g.1 = .mk β.toFun β.map_zero →
        (∀ l, EquivalentFunctors
          (piObj.map (fun _ : FinPointed.Hom.Over g.1 l ↦ free.{u}) ≫ functor g l)
          (nerveProductOp LightProfinite.{u} (FinPointed.Hom.Over g.1 l) ≫ free.{u})) →
        homMk (e a) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
          homMk (edgeMk g) ≫ homMk (e b) :=
  isUniversal_free.exists_commAlgebra carrierClass_solidSpectra
    cocompleteStable_iff_of_isCategoricalEquivalence hasColimits
      cocompleteStable_functors_solidCoverCones
      fun R i ↦ exists_solidCoverCones_partialProduct R i

end LightProfinite.solidSpectra

end
