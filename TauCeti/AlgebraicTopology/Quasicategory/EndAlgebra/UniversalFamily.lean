/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.PresentableFamily
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.UniverseBound
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorSelf

/-!
# The universal family of presentable symmetric monoidal `∞`-categories

Let `κ` be an uncountable regular cardinal in the universe `w`. The `∞`-category `CAlg(Pr^L_κ)` of
commutative algebras in `Pr^L_κ` has a model `K` in the universe `w + 1`, and the identity of
`CAlg(Pr^L_κ)` corresponds to a strict family of `κ`-presentable symmetric monoidal quasicategories
over the simplices of `K`. For each vertex `c` of `K`, with the member `C` of this family, the
endomorphism algebras of the units give a functor

`End(1) : CAlg(Pr^L_κ)_{C/} ⟶ CAlg(C)`.

Here `Pr^L_κ` is represented by the symmetric monoidal quasicategory `RexTensor κ`.

## Main definitions and results

* `SSet.PresentableTensor.quasiInverse`: Gabriel–Ulmer duality as a map of `∞`-operads.
* `SSet.UniversalPresentableFamily κ`: small models of `CAlg(Pr^L_κ)` with the universal family.
* `SSet.nonempty_universalPresentableFamily`: they exist.
* `SSet.UniversalPresentableFamily.exists_isEndFunctor`: the functors `End(1)`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad

namespace SSet

open QCat MultilinearOperators

variable {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)

/-- **Gabriel–Ulmer duality as a map of `∞`-operads**: a small quasicategory with `κ`-small colimits
is sent to its `κ`-filtered cocompletion. -/
noncomputable def PresentableTensor.quasiInverse :
    InfinityOperad.Hom (RexTensor.proj.{w, w + 1} κ)
      (projection (toFinPointed smallShape.{w, w + 1} (PresentableTensor.objects.{w, w + 1} κ))) :=
  (PresentableTensor.exists_quasiInverse hκ hκ').choose_spec.choose_spec.choose

/-- The quasi-inverse factors through the functors that preserve `κ`-compact objects, and it is
inverse to the passage to `κ`-compact objects. -/
lemma PresentableTensor.exists_quasiInverse_hom_eq :
    ∃ s : RexTensor.{w, w + 1} κ ⟶ PresentableTensor.{w, w + 1} κ,
      (quasiInverse hκ hκ').hom = s ≫ ι κ ∧
        EquivalentFunctors (s ≫ toRexTensor κ) (𝟙 _) := by
  obtain ⟨h, -, hH⟩ :=
    (PresentableTensor.exists_quasiInverse hκ hκ').choose_spec.choose_spec.choose_spec
  exact ⟨_, h, (EquivalentFunctors.of_homotopy _ hH).symm⟩

/-- A model of `CAlg(Pr^L_κ)` in the universe `w + 1`, with the universal strict family of
`κ`-presentable symmetric monoidal quasicategories over it. -/
structure UniversalPresentableFamily where
  /-- The small model of `CAlg(Pr^L_κ)`. -/
  base : SSet.{w + 1}
  /-- It is a quasicategory. -/
  quasicategory : Quasicategory base
  /-- The comparison with `CAlg(Pr^L_κ)`. -/
  comparison : uliftFunctor.{w + 2}.obj base ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ)
  /-- The comparison is an equivalence. -/
  isCategoricalEquivalence_comparison :
    IsCategoricalEquivalence (X := ⟨uliftFunctor.{w + 2}.obj base, inferInstance⟩)
      (Y := ⟨commAlgebras (RexTensor.proj.{w, w + 1} κ), inferInstance⟩)
        (ObjectProperty.homMk comparison)
  /-- The strict family. -/
  family : PresentableFamily κ base
  /-- The strict family is classified by the comparison. -/
  isClassifiedBy : family.IsClassifiedBy
    (comparison ≫ functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ'))

/-- **The universal family exists.** -/
theorem nonempty_universalPresentableFamily : Nonempty (UniversalPresentableFamily hκ hκ') := by
  have := RexTensor.symmetricMonoidal.{w, w + 1} hκ'
  have h := RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ'
  have := h.isCardinalAccessible
  have := h.hasColimitsOfSize
  have : HasCardinalSmallColimits
      (fiber (RexTensor.proj.{w, w + 1} κ) (FinPointed.mk 1).vertex : SSet) κ :=
    .of_hasColimitsOfSize.{w, w + 2} _ _
  have := IsCardinalAccessible.isLocallySmall (κ := κ)
    (C := (fiber (RexTensor.proj.{w, w + 1} κ) (FinPointed.mk 1).vertex : SSet))
  have := IsLocallySmall.mono.{w, w + 1}
    (fiber (RexTensor.proj.{w, w + 1} κ) (FinPointed.mk 1).vertex : SSet)
  have := IsCardinalAccessible.essentiallySmall_homotopyCategory.{w, w + 2}
    (fiber (RexTensor.proj.{w, w + 1} κ) (FinPointed.mk 1).vertex : SSet) κ
  obtain ⟨K, _, j, hj⟩ := commAlgebras.exists_isCategoricalEquivalence_uliftFunctor_obj.{w + 1,
    w + 2} (RexTensor.proj.{w, w + 1} κ)
  obtain ⟨S, hS⟩ := PresentableFamily.exists_isClassifiedBy
    (j ≫ functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ'))
  exact ⟨⟨K, inferInstance, j, hj, S, hS⟩⟩

namespace UniversalPresentableFamily

attribute [instance] quasicategory

variable {hκ hκ'} (S : UniversalPresentableFamily hκ hκ')

/-- The member of the universal family at a vertex, as a functor from finite pointed sets to
quasicategories. It is the symmetric monoidal quasicategory given by the commutative algebra. -/
abbrev member (c : S.base _⦋0⦌) : FinPointed.{w + 1} ⥤ SSet.{w + 1} :=
  monoidFamily.member S.family.functor (SimplexIndex.vertex c)

/-- **The functor `End(1)`** exists on the undercategories of `CAlg(Pr^L_κ)`. -/
theorem exists_isEndFunctor (c : S.base _⦋0⦌) (u : ((S.member c).obj (.mk 0)) _⦋0⦌) :
    ∃ R : (cosliceModel S.base c : SSet.{w + 1}) ⟶
        commAlgebras (Functor.weightedNerve.π (S.member c)),
      IsEndFunctor S.family.functor c u R :=
  S.family.exists_isEndFunctor hκ hκ' c u

end UniversalPresentableFamily

end SSet

end
