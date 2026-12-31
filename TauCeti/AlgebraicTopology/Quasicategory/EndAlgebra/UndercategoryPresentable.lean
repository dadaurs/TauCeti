/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UniversalFamily
public import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.UndercategoryModel
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.ForgetHom
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ModuleAdjunction
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ModuleObject
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorSelf
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

/-!
# The commutative algebras under `C` in `Pr^L_κ` form a presentable quasicategory

The undercategories of the small model of `CAlg(Pr^L_κ)` are `κ`-accessible with small colimits. By
the comparison of commutative algebras in modules with an undercategory, the undercategory of `C` is
equivalent to `CAlg(Mod_C(Pr^L_κ))`. Since `Mod_C(Pr^L_κ)` is itself `κ`-presentably symmetric
monoidal, it is equivalent to a member of the universal family, whose commutative algebras are
`κ`-accessible with small colimits.

## Main results

* `SSet.UniversalPresentableFamily.isPresentable_commAlgebras_member`: the same for the commutative
  algebras in a member of the universal family.
* `SSet.UniversalPresentableFamily.isPresentable_undercategory`: the undercategories are
  `κ`-accessible with small colimits.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

namespace SSet.UniversalPresentableFamily

open QCat

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') (c : S.base _⦋0⦌)

private lemma exists_isCategoricalEquivalence_undercategory :
    ∃ (c' : S.base _⦋0⦌) (Z : QCat.{w + 2})
      (U : Z ⟶ ⟨uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1}), inferInstance⟩)
      (W : ⟨uliftFunctor.{w + 2}.obj
        (commAlgebras (Functor.weightedNerve.π (S.member c')) : SSet), inferInstance⟩ ⟶ Z),
      IsCategoricalEquivalence U ∧ IsCategoricalEquivalence W := by
  have hR := RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ'
  have := hR.symmetricMonoidal
  have : CoCartesianFibration (RexTensor.proj.{w, w + 1} κ) :=
    SymmetricMonoidal.toCoCartesianFibration
  have := hR.hasColimitsOfSize
  have hM := hR.modulesOver hκ' (S.algebra c)
  have := hM.symmetricMonoidal
  have : CoCartesianFibration (modulesOver.π (S.algebra c)) :=
    SymmetricMonoidal.toCoCartesianFibration
  have := hM.innerFibration
  obtain ⟨U, -, hU⟩ := modulesOver.exists_isCategoricalEquivalence_cosliceModel
    (hR.preservesTensorColimits.hasFiberwiseRealizations_of_small.{w, w + 2})
    S.comparison S.isCategoricalEquivalence_comparison ⟨c⟩
  obtain ⟨E⟩ := S.nonempty_endFunctor hM
  exact ⟨E.vertex, _, _, _, hU, E.isCategoricalEquivalence_algebraComparison⟩

/-- **The commutative algebras in a member of the universal family** form a `κ`-accessible
quasicategory with small colimits. -/
theorem isPresentable_commAlgebras_member :
    IsPresentable.{w, w + 1} (commAlgebras (Functor.weightedNerve.π (S.member c)) : SSet) ∧
      IsCardinalAccessible (commAlgebras (Functor.weightedNerve.π (S.member c)) : SSet) κ := by
  have hq := S.isCardinalPresentablyMonoidal_member c
  have h₀ := (hq.isCardinalAccessible_algebraFunctors hκ').1
  have := hq.hasColimitsOfSize_algebraFunctors hκ'
  let i : (⟨algebraFunctors (Functor.weightedNerve.π (S.member c)), inferInstance⟩ :
      QCat.{w + 1}) ⟶ ⟨commAlgebras (Functor.weightedNerve.π (S.member c)), inferInstance⟩ :=
    ObjectProperty.homMk (commAlgebrasIso _).inv
  have : IsIso i := ⟨ObjectProperty.homMk (commAlgebrasIso _).hom,
    ObjectProperty.hom_ext _ (commAlgebrasIso _).inv_hom_id,
    ObjectProperty.hom_ext _ (commAlgebrasIso _).hom_inv_id⟩
  have : IsAccessible.{w} (algebraFunctors (Functor.weightedNerve.π (S.member c)) : SSet) :=
    ⟨κ, h₀⟩
  have hi := IsCategoricalEquivalence.of_isIso i
  exact ⟨hi.isPresentable_iff.{w, w + 1}.1 ⟨⟩, (hi.isCardinalAccessible_iff κ).1 h₀⟩

/-- **The undercategories of `CAlg(Pr^L_κ)` are presentable and `κ`-accessible.** -/
theorem isPresentable_undercategory :
    IsPresentable.{w, w + 2}
        (uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1})) ∧
      IsCardinalAccessible
        (uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1})) κ := by
  obtain ⟨c', Z, U, W, hU, hW⟩ := exists_isCategoricalEquivalence_undercategory (S := S) (c := c)
  obtain ⟨_, _⟩ := S.isPresentable_commAlgebras_member c'
  have h₃ : IsCardinalAccessible (uliftFunctor.{w + 2}.obj
      (commAlgebras (Functor.weightedNerve.π (S.member c')) : SSet)) κ :=
    isCardinalAccessible_uliftFunctor_obj.{w, w + 2, w + 1}
  have h₄ : HasColimitsOfSize.{w, w + 2} (uliftFunctor.{w + 2}.obj
      (commAlgebras (Functor.weightedNerve.π (S.member c')) : SSet)) :=
    hasColimitsOfSize_uliftFunctor_obj.{w, w + 2, w + 1}
  have : IsAccessible.{w} (uliftFunctor.{w + 2}.obj
      (commAlgebras (Functor.weightedNerve.π (S.member c')) : SSet)) := ⟨κ, h₃⟩
  exact ⟨(hW.comp hU).isPresentable_iff.{w, w + 2}.1 ⟨⟩,
    ((hW.comp hU).isCardinalAccessible_iff κ).1 h₃⟩

end SSet.UniversalPresentableFamily
