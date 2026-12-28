/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Convolution
public import TauCeti.Condensed.Light.ProductCovers
public import TauCeti.Condensed.Light.UniversalProperty
import TauCeti.Condensed.Light.Presentable

/-!
# The tensor product of light condensed spectra

Let `Cond(Sp)` be the quasicategory of light condensed spectra, and let `S ↦ 𝕊[S]` be its universal
functor from light profinite sets. We show that `Cond(Sp)` is a commutative algebra in the
`∞`-operad of locally small stable quasicategories with small colimits, with functors of several
variables which preserve small colimits in each variable. In other words, light condensed spectra
have a tensor product, commutative and associative up to coherent homotopy, which preserves small
colimits in each variable. The operations are determined by the equivalences
`𝕊[S] ⊗ 𝕊[T] ≃ 𝕊[S × T]`, and the unit is `𝕊[pt]`.

The construction does not use tensor products of presentable quasicategories: the operations extend
the products of light profinite sets, since these preserve finite disjoint unions and hypercovers in
each variable.

## Main definitions

* `LightProfinite.condensedSpectra.free`: the universal functor `S ↦ 𝕊[S]`.

## Main results

* `LightProfinite.condensedSpectra.isUniversal_free`: the universal property of this functor.
* `LightProfinite.condensedSpectra.exists_tensor`: the tensor products of finite families.
* `LightProfinite.condensedSpectra.nonempty_iso_tensor`: the tensor product of the objects `𝕊[T i]`
  is `𝕊[∏ i, T i]`.
* `LightProfinite.condensedSpectra.exists_commAlgebra`: the commutative algebra structure.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 2 and 3.
* J. Lurie, *Higher Algebra*, §4.8.1 and §4.8.2.
-/

public section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SimplicialNerve SSet ColimitSketch
  MultilinearOperators HomotopyCategory IsMultilinearMonoid TauCeti

namespace LightProfinite.condensedSpectra

attribute [local instance] uliftCategory

/-- The functor `S ↦ 𝕊[S]` from light profinite sets to light condensed spectra. -/
noncomputable def free : (nerve LightProfinite.{u}ᵒᵖ).op ⟶ condensedSpectra.{u} :=
  exists_isUniversal.{u}.choose

/-- The functor `S ↦ 𝕊[S]` is universal among the functors to locally small stable quasicategories
with small colimits that take finite disjoint unions to coproducts and light profinite hypercovers
to colimit cocones. -/
theorem isUniversal_free : ColimitSketch.IsUniversal (X := ofCones.{u} coverCones.{u})
    cocompleteStable.{u} free.{u} :=
  exists_isUniversal.{u}.choose_spec

private lemma hasColimits (D : QCat.{u + 1}) (hD : cocompleteStable.{u} D) :
    HasColimitsOfShapes smallShape.{u, u + 1} D.obj :=
  hasColimitsOfShapes_smallShape_iff.2 hD.2.1

private lemma functors_coverCones (D : QCat.{u + 1}) (hD : cocompleteStable.{u} D) :
    cocompleteStable.{u} ⟨(ofCones.{u} coverCones.{u}).functors D.obj, inferInstance⟩ := by
  obtain ⟨A, _, _, k, hk⟩ := exists_small_isWeakCategoricalEquivalence.{u}
  exact cocompleteStable_functors_ofCones hk small_of_nonempty_coverCones hD

instance : IsColimitClass smallShape.{u, u + 1} (QCat.carrierClass cocompleteStable.{u}) :=
  QCat.isColimitClass_carrierClass hasColimits

/-- Light condensed spectra form a locally small stable quasicategory with small colimits. -/
theorem carrierClass_condensedSpectra :
    QCat.carrierClass cocompleteStable.{u} (condensedSpectra.{u} : SSet) :=
  ⟨inferInstance, cocompleteStable_condensedSpectra⟩

/-- **Tensor products of light condensed spectra.** For each finite set `S` there is a functor
`⨂ : Cond(Sp) ^ S ⟶ Cond(Sp)` which preserves small colimits in each variable, with a natural
equivalence `⨂ i, 𝕊[T i] ≃ 𝕊[∏ i, T i]` for light profinite sets `T i`. -/
theorem exists_tensor (S : Type) [Finite S] :
    ∃ T : (piObj fun _ : S ↦ (condensedSpectra.{u} : SSet)) ⟶ condensedSpectra.{u},
      (ColimitSketch.pi fun _ : S ↦
        .ofSSet smallShape.{u, u + 1} (condensedSpectra.{u} : SSet)).IsContinuous T ∧
      EquivalentFunctors (piObj.map (fun _ : S ↦ free.{u}) ≫ T)
        (nerveProductOp LightProfinite.{u} S ≫ free.{u}) := by
  classical
  exact isUniversal_free.exists_tensor cocompleteStable_condensedSpectra
    cocompleteStable_iff_of_isCategoricalEquivalence hasColimits functors_coverCones
      exists_coverCones_partialProduct

/-- The object of the opposite of the nerve of the opposite category given by a light profinite
set. -/
@[expose]
noncomputable def vertex (T : LightProfinite.{u}) : (nerve LightProfinite.{u}ᵒᵖ).op _⦋0⦌ :=
  opObjEquiv.symm (nerveEquiv.symm (op T))

/-- **Tensor products of free objects.** The tensor product of the objects `𝕊[T i]` is
equivalent to `𝕊[∏ i, T i]`. For the empty family, this says that the unit is `𝕊[pt]`. -/
theorem nonempty_iso_tensor {S : Type} [Finite S]
    {t : (piObj fun _ : S ↦ (condensedSpectra.{u} : SSet)) ⟶ condensedSpectra.{u}}
    (ht : EquivalentFunctors (piObj.map (fun _ : S ↦ free.{u}) ≫ t)
      (nerveProductOp LightProfinite.{u} S ≫ free.{u})) (T : S → LightProfinite.{u}) :
    Nonempty (HomotopyCategory.mk (t.app _ fun i ↦ free.app _ (vertex (T i))) ≅
      HomotopyCategory.mk (free.app _ (vertex (∏ᶜ T)))) := by
  have h := ht.nonempty_iso_app fun i ↦ vertex (T i)
  rw [vertex, ← nerveProductOp_app_vertex]
  exact h

/-- **The symmetric monoidal structure on light condensed spectra.** The quasicategory `Cond(Sp)` is
a commutative algebra in the `∞`-operad of locally small stable quasicategories with small colimits
and functors which preserve small colimits in each variable. More precisely, there are such an
algebra `R` and equivalences `e n` from the sequence `(Cond(Sp), …, Cond(Sp))` to `R⟨n⟩` over the
identity of `⟨n⟩`. Under these equivalences, the operation of `R` given by a map `β` of finite
pointed sets is each morphism over `β` whose components `T` satisfy
`T (𝕊[S i])_i ≃ 𝕊[∏ i, S i]`, naturally in the light profinite sets `S i`. In particular the unit
is `𝕊[pt]` and the product satisfies `𝕊[S] ⊗ 𝕊[T] ≃ 𝕊[S × T]`. -/
theorem exists_commAlgebra :
    ∃ (R : (InfinityOperad.commAlgebras (projection (toFinPointed smallShape.{u, u + 1}
        (QCat.carrierClass cocompleteStable.{u}))) : SSet) _⦋0⦌)
      (e : ∀ n : FinPointed.{u + 2}, Edge
        ((vertexEquiv _).symm (constantSequence smallShape.{u, u + 1}
          carrierClass_condensedSpectra.{u} (.mk n.len)))
        ((ihomOver.obj₀Equiv R.val).val.app _ (nerveEquiv.symm n))),
      (∀ n, (e n).IsEquivalence) ∧
      (∀ n, ((e n).map (projection (toFinPointed smallShape.{u, u + 1}
        (QCat.carrierClass cocompleteStable.{u})))).edge =
          (nerve.edgeMk (𝟙 (FinPointed.mk.{u + 2} n.len))).edge) ∧
      ∀ ⦃a b : FinPointed.{u + 2}⦄ (β : a ⟶ b)
        (g : constantSequence smallShape.{u, u + 1} carrierClass_condensedSpectra.{u}
            (.mk a.len) ⟶
          constantSequence smallShape.{u, u + 1} carrierClass_condensedSpectra.{u} (.mk b.len)),
        g.1 = .mk β.toFun β.map_zero →
        (∀ l, EquivalentFunctors
          (piObj.map (fun _ : FinPointed.Hom.Over g.1 l ↦ free.{u}) ≫ functor g l)
          (nerveProductOp LightProfinite.{u} (FinPointed.Hom.Over g.1 l) ≫ free.{u})) →
        homMk (e a) ≫ homMk ((nerve.edgeMk β).map (ihomOver.obj₀Equiv R.val).val) =
          homMk (edgeMk g) ≫ homMk (e b) :=
  isUniversal_free.exists_commAlgebra carrierClass_condensedSpectra
    cocompleteStable_iff_of_isCategoricalEquivalence hasColimits functors_coverCones
      fun R i ↦ exists_coverCones_partialProduct R i

end LightProfinite.condensedSpectra

end
