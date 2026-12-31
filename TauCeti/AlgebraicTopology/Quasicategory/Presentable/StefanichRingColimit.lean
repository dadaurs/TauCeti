/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.WeakLimit
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PrLSequentialColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.StefanichRing
public import TauCeti.CategoryTheory.Bicategory.Tower.Transport
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PrLTower

/-!
# Stefanich rings as a colimit of presentable quasicategories

Let `κ` be an uncountable regular cardinal. The functors `End(1) : CAlg((n + 1)Pr) ⟶ CAlg(nPr)` have
fully faithful left adjoints `A ↦ Mod_A(nPr)`, which preserve small colimits and `κ`-compact
objects. We show that the quasicategory `StRing` of Stefanich rings, which is defined as the limit
along the functors `End(1)`, is `κ`-presentable and is the colimit along the left adjoints, in the
quasicategory `Pr^L_κ` of `κ`-presentable quasicategories:

`StRing = colim (CAlg(1Pr) ⟶ CAlg(2Pr) ⟶ ⋯) = lim (CAlg(1Pr) ⟵ CAlg(2Pr) ⟵ ⋯)`.

## Main definitions and results

* `SSet.nPr.algebras`: the quasicategory `CAlg((n + 1)Pr)`.
* `SSet.nPr.algebraEnd`: the functor `End(1)` as a morphism of quasicategories.
* `SSet.nPr.exists_adjunction_algebraEnd`: its left adjoint.
* `SSet.stefanichRing.exists_isSequentialColimit`: Stefanich rings as a colimit.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Definition 3.13.
-/

public section

universe w

open CategoryTheory Simplicial Opposite Bicategory TauCeti

namespace SSet

open QCat

variable {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)

/-- The quasicategory `CAlg((n + 1)Pr)` of commutative algebras in presentable
`(∞, n + 1)`-categories. -/
@[expose]
noncomputable def nPr.algebras (n : ℕ) : QCat.{w + 2} :=
  ⟨InfinityOperad.commAlgebras (nPr hκ hκ' n).proj, inferInstance⟩

/-- The functor `End(1) : CAlg((n + 2)Pr) ⟶ CAlg((n + 1)Pr)` as a morphism of quasicategories. -/
@[expose]
noncomputable def nPr.algebraEnd (n : ℕ) : nPr.algebras hκ hκ' (n + 1) ⟶ nPr.algebras hκ hκ' n :=
  ObjectProperty.homMk (nPr.unitEnd hκ hκ' n)

/-- The quasicategory `CAlg((n + 1)Pr)` is `κ`-presentable. -/
theorem nPr.cardinalPresentableObjects_algebras (n : ℕ) :
    cardinalPresentableObjects.{w, w + 2} κ (nPr.algebras hκ hκ' n) :=
  (nPr hκ hκ' n).isCardinalPresentablyMonoidal.cardinalPresentableObjects_commAlgebras hκ hκ'

/-- The functor `End(1) : CAlg((n + 2)Pr) ⟶ CAlg((n + 1)Pr)` has a fully faithful left adjoint
`A ↦ Mod_A((n + 1)Pr)`, which preserves small colimits and `κ`-compact objects. -/
theorem nPr.exists_adjunction_algebraEnd (n : ℕ) :
    ∃ L : nPr.algebras hκ hκ' n ⟶ nPr.algebras hκ hκ' (n + 1),
      Nonempty (L ⊣ nPr.algebraEnd hκ hκ' n) ∧ IsFullyFaithful L.hom ∧
        preservesColimitsAndCompactObjects.{w} κ L := by
  rw [nPr.algebraEnd, nPr.unitEnd_def]
  exact @CardinalPresentablyMonoidal.exists_adjunction_unitEnd _ hκ hκ' (nPr hκ hκ' n)
    (nPr.algebras hκ hκ' n).property (nPr.algebras hκ hκ' (n + 1)).property

namespace stefanichRing

/-- **Stefanich rings as a colimit** (Definition 3.13 of Scholze's *Geometry and Higher Category
Theory*). The quasicategory of Stefanich rings, defined as the limit of the quasicategories
`CAlg((n + 1)Pr)` along the functors `End(1)`, is `κ`-presentable. The functors `End(1)` have fully
faithful left adjoints `L n`, and the projections of the limit have left adjoints `c.ι n`. All of
them preserve small colimits and `κ`-compact objects, and they exhibit the quasicategory of
Stefanich rings as the colimit of the sequence of the functors `L n` in the quasicategory
`PrLCardinal κ`. Under the adjunctions, the colimit cocone corresponds to the limit cone. -/
theorem exists_isSequentialColimit :
    ∃ (hS : cardinalPresentableObjects.{w, w + 2} κ (omega (nPr.algebraEnd hκ hκ')))
      (L : ∀ n, nPr.algebras hκ hκ' n ⟶ nPr.algebras hκ hκ' (n + 1))
      (adj : ∀ n, L n ⊣ nPr.algebraEnd hκ hκ' n)
      (hL : ∀ n, preservesColimitsAndCompactObjects.{w} κ (L n))
      (c : TowerCocone L (omega (nPr.algebraEnd hκ hκ')))
      (a : ∀ n, c.ι n ⊣ (ObjectProperty.homMk (level hκ hκ' n) :
        omega (nPr.algebraEnd hκ hκ') ⟶ nPr.algebras hκ hκ' n))
      (hc : ∀ n, preservesColimitsAndCompactObjects.{w} κ (c.ι n)),
      (∀ n, IsFullyFaithful (L n).hom) ∧ c.mate adj a = omegaCone (nPr.algebraEnd hκ hκ') ∧
        IsSequentialColimit
          (fun n ↦ prLEdge (nPr.cardinalPresentableObjects_algebras hκ hκ' n)
            (nPr.cardinalPresentableObjects_algebras hκ hκ' (n + 1)) (L n) (hL n))
          fun n ↦ prLEdge (nPr.cardinalPresentableObjects_algebras hκ hκ' n) hS (c.ι n) (hc n) := by
  choose L adj hL hL' using nPr.exists_adjunction_algebraEnd hκ hκ'
  obtain ⟨hS, c, a, hc, h, -, hc'⟩ := exists_isWeakColimitAt_omega.{w, w + 2} (fun n ↦ (adj n).some)
    hκ' hκ (nPr.cardinalPresentableObjects_algebras hκ hκ') hL'
  exact ⟨hS, L, fun n ↦ (adj n).some, hL', c, a, hc, hL, h, hc'⟩

end stefanichRing

end SSet

end
