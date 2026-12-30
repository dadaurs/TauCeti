/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidalAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorSelf

/-!
# The tower of presentable `(∞, n)`-categories

Let `κ` be an uncountable regular cardinal. We construct the quasicategories `nPr = nPr^L_κ` of
Scholze's *Geometry and Higher Category Theory*. The first one is `1Pr = Pr^L_κ` with the tensor
product of `κ`-presentable quasicategories. Each `nPr` is a `κ`-presentably symmetric monoidal
quasicategory, hence gives a commutative algebra object of `Pr^L_κ`, and `(n + 1)Pr` is the
quasicategory of modules over it, with the relative tensor product:

`(n + 1)Pr = Mod_{nPr}(Pr^L_κ)`.

In this file `Pr^L_κ` is represented by the symmetric monoidal quasicategory `RexTensor κ`, which is
equivalent to it by `SSet.RexTensor.isCategoricalEquivalence_prLUnderlying`. All the quasicategories
`nPr` live in the same universe `w + 2`: the commutative algebra object is built from the
essentially small quasicategory of `κ`-compact objects.

## Main definitions

* `SSet.CardinalPresentablyMonoidal κ`: `κ`-presentably symmetric monoidal quasicategories.
* `SSet.CardinalPresentablyMonoidal.algebra`: the commutative algebra object of `Pr^L_κ` given by
  one.
* `SSet.CardinalPresentablyMonoidal.modules`: the quasicategory of modules over it in `Pr^L_κ`.
* `SSet.nPr`: the tower, where `nPr n` stands for `(n + 1)Pr`.

## Main results

* `SSet.CardinalPresentablyMonoidal.isAssociatedAlgebra_algebra`
* `SSet.nPr_zero`, `SSet.nPr_succ`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, after Theorem 3.11.
-/

public section

universe w

open CategoryTheory Simplicial Opposite TauCeti SSet.InfinityOperad

namespace SSet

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

/-- A small model of the `κ`-compact objects. -/
noncomputable def smallModel (C : CardinalPresentablyMonoidal κ) :
    SmallCompactMonoid.{w, w + 2} κ C.proj :=
  C.isCardinalPresentablyMonoidal.nonempty_smallCompactMonoid.some

/-- The commutative algebra object of `Pr^L_κ` given by a `κ`-presentably symmetric monoidal
quasicategory. -/
noncomputable def algebra (hκ' : Cardinal.aleph0 < κ) (C : CardinalPresentablyMonoidal κ) :
    (commAlgebras (RexTensor.proj.{w, w + 1} κ) : SSet) _⦋0⦌ :=
  (C.smallModel.exists_isAssociatedAlgebra.{w, w + 2, w + 1}
    C.isCardinalPresentablyMonoidal hκ').choose

/-- The commutative algebra object is characterized by a universal property. -/
theorem isAssociatedAlgebra_algebra (hκ' : Cardinal.aleph0 < κ)
    (C : CardinalPresentablyMonoidal κ) :
    C.smallModel.IsAssociatedAlgebra C.isCardinalPresentablyMonoidal hκ' (C.algebra hκ') :=
  (C.smallModel.exists_isAssociatedAlgebra.{w, w + 2, w + 1}
    C.isCardinalPresentablyMonoidal hκ').choose_spec.1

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
  operators := modulesOver (C.algebra hκ')
  proj := modulesOver.π (C.algebra hκ')
  isCardinalPresentablyMonoidal :=
    (RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ').modulesOver hκ' _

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
