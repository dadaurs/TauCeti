/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.EndFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.PresentableAdjunction

/-!
# The tower of presentable `(∞, n)`-categories

Let `κ` be an uncountable regular cardinal. We construct the quasicategories `nPr = nPr^L_κ` of
Scholze's *Geometry and Higher Category Theory*. The first one is `1Pr = Pr^L_κ` with the tensor
product of `κ`-presentable quasicategories. Each `nPr` is a `κ`-presentably symmetric monoidal
quasicategory, hence gives a commutative algebra object of `Pr^L_κ`, and `(n + 1)Pr` is the
quasicategory of modules over it, with the relative tensor product:

`(n + 1)Pr = Mod_{nPr}(Pr^L_κ)`.

The commutative algebra object is a vertex of a fixed small model of `CAlg(Pr^L_κ)` such that the
member at this vertex of the universal family of `κ`-presentable symmetric monoidal quasicategories
is equivalent to `nPr`. It comes with the functor `End(1) : CAlg((n + 1)Pr) ⟶ CAlg(nPr)`.

In this file `Pr^L_κ` is represented by the symmetric monoidal quasicategory `RexTensor κ`, which is
equivalent to it by `SSet.RexTensor.isCategoricalEquivalence_prLUnderlying`. All the quasicategories
`nPr` live in the same universe `w + 2`: the commutative algebra object is built from the
essentially small quasicategory of `κ`-compact objects.

## Main definitions

* `SSet.CardinalPresentablyMonoidal κ`: `κ`-presentably symmetric monoidal quasicategories.
* `SSet.universalPresentableFamily`: a choice of the universal family.
* `SSet.CardinalPresentablyMonoidal.algebra`: the commutative algebra object of `Pr^L_κ` given by
  one.
* `SSet.CardinalPresentablyMonoidal.modules`: the quasicategory of modules over it in `Pr^L_κ`.
* `SSet.CardinalPresentablyMonoidal.unitEnd`: the functor `End(1)` from the commutative algebras of
  `Mod_C(Pr^L_κ)` to the commutative algebras of `C`.
* `SSet.nPr`: the tower, where `nPr n` stands for `(n + 1)Pr`.

## Main results

* `SSet.CardinalPresentablyMonoidal.exists_isFiberwiseEquivalence_member`: the algebra given by `C`
  classifies a symmetric monoidal quasicategory equivalent to `C`.
* `SSet.CardinalPresentablyMonoidal.exists_adjunction_unitEnd`: the functor `End(1)` has a fully
  faithful left adjoint, which is a morphism of `Pr^L_κ`.
* `SSet.nPr_zero`, `SSet.nPr_succ`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, after Theorem 3.11.
-/

public section

universe w

open CategoryTheory Simplicial Opposite TauCeti SSet.InfinityOperad

namespace SSet

/-- A choice of a small model of `CAlg(Pr^L_κ)` with the universal family over it. -/
noncomputable def universalPresentableFamily {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) : UniversalPresentableFamily hκ hκ' :=
  (nonempty_universalPresentableFamily hκ hκ').some

variable (κ : Cardinal.{w})

/-- A `κ`-presentably symmetric monoidal quasicategory. -/
structure CardinalPresentablyMonoidal where
  /-- The total space. -/
  operators : SSet.{w + 2}
  /-- The coCartesian fibration over finite pointed sets. -/
  proj : operators ⟶ nerve FinPointed.{w + 2}
  /-- It is a `κ`-presentably symmetric monoidal quasicategory. -/
  isCardinalPresentablyMonoidal : IsCardinalPresentablyMonoidal.{w, w + 2} κ proj

namespace CardinalPresentablyMonoidal

variable {κ}

/-- A vertex of the universal family which represents `C`, with the data that define the functor
`End(1)`. -/
noncomputable def endFunctor (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (C : CardinalPresentablyMonoidal κ) : (universalPresentableFamily hκ hκ').EndFunctor C.proj :=
  (UniversalPresentableFamily.nonempty_endFunctor _ C.isCardinalPresentablyMonoidal).some

/-- The commutative algebra object of `Pr^L_κ` given by a `κ`-presentably symmetric monoidal
quasicategory. -/
noncomputable def algebra (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (C : CardinalPresentablyMonoidal κ) :
    (commAlgebras (RexTensor.proj.{w, w + 1} κ) : SSet) _⦋0⦌ :=
  (universalPresentableFamily hκ hκ').algebra (C.endFunctor hκ hκ').vertex

/-- The commutative algebra object given by `C` is a member of the universal family, and the
corresponding symmetric monoidal quasicategory is equivalent to `C`. -/
theorem exists_isFiberwiseEquivalence_member (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (C : CardinalPresentablyMonoidal κ) [InnerFibration C.proj] :
    ∃ c, (universalPresentableFamily hκ hκ').algebra c = C.algebra hκ hκ' ∧
      ∃ F : CoCartesianFunctor (Functor.weightedNerve.π
        (uliftMonoid.{w + 1, w + 2} ((universalPresentableFamily hκ hκ').member c))) C.proj,
          F.IsFiberwiseEquivalence :=
  ⟨_, rfl, _, (C.endFunctor hκ hκ').isFiberwiseEquivalence⟩

/-- The `κ`-presentably symmetric monoidal quasicategory `Pr^L_κ`. -/
@[expose, simps]
noncomputable def presentable (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    CardinalPresentablyMonoidal κ where
  operators := RexTensor.{w, w + 1} κ
  proj := RexTensor.proj.{w, w + 1} κ
  isCardinalPresentablyMonoidal := RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ'

/-- The `κ`-presentably symmetric monoidal quasicategory `Mod_C(Pr^L_κ)` of modules over a
`κ`-presentably symmetric monoidal quasicategory `C`, with the relative tensor product. -/
@[expose, simps]
noncomputable def modules (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (C : CardinalPresentablyMonoidal κ) : CardinalPresentablyMonoidal κ where
  operators := modulesOver (C.algebra hκ hκ')
  proj := modulesOver.π (C.algebra hκ hκ')
  isCardinalPresentablyMonoidal :=
    (RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ').modulesOver hκ' _

/-- **The functor `End(1)`** from the commutative algebras of `Mod_C(Pr^L_κ)` to the commutative
algebras of `C`. It sends `D` to the endomorphism algebra of the unit of `D`. -/
noncomputable def unitEnd (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (C : CardinalPresentablyMonoidal κ) :
    (commAlgebras (C.modules hκ hκ').proj : SSet) ⟶ commAlgebras C.proj :=
  (C.endFunctor hκ hκ').functor

/-- The functor `End(1) : CAlg(Mod_C(Pr^L_κ)) ⟶ CAlg(C)` has a fully faithful left adjoint
`A ↦ Mod_A(C)`, which preserves small colimits and `κ`-compact objects. -/
theorem exists_adjunction_unitEnd (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (C : CardinalPresentablyMonoidal κ) [(commAlgebras C.proj : SSet).Quasicategory]
    [(commAlgebras (C.modules hκ hκ').proj : SSet).Quasicategory] :
    ∃ L : (⟨commAlgebras C.proj, inferInstance⟩ : QCat.{w + 2}) ⟶
        ⟨commAlgebras (C.modules hκ hκ').proj, inferInstance⟩,
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk (C.unitEnd hκ hκ'))) ∧
        IsFullyFaithful L.hom ∧ QCat.preservesColimitsAndCompactObjects.{w} κ L :=
  have : (commAlgebras (modulesOver.π ((universalPresentableFamily hκ hκ').algebra
    (C.endFunctor hκ hκ').vertex)) : SSet).Quasicategory :=
      inferInstanceAs ((commAlgebras (C.modules hκ hκ').proj : SSet).Quasicategory)
  (C.endFunctor hκ hκ').exists_adjunction_preservesCompactObjects C.isCardinalPresentablyMonoidal

end CardinalPresentablyMonoidal

variable {κ}

/-- **Presentable `(∞, n)`-categories.** The tower of `κ`-presentably symmetric monoidal
quasicategories `1Pr = Pr^L_κ` and `(n + 1)Pr = Mod_{nPr}(Pr^L_κ)`. The term `nPr n` of the tower is
`(n + 1)Pr`. -/
@[expose]
noncomputable def nPr (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) (n : ℕ) :
    CardinalPresentablyMonoidal κ :=
  match n with
  | 0 => .presentable hκ hκ'
  | n + 1 => (nPr hκ hκ' n).modules hκ hκ'

@[simp]
lemma nPr_zero (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    nPr hκ hκ' 0 = .presentable hκ hκ' := rfl

lemma nPr_succ (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) (n : ℕ) :
    nPr hκ hκ' (n + 1) = (nPr hκ hκ' n).modules hκ hκ' := rfl

end SSet

end
