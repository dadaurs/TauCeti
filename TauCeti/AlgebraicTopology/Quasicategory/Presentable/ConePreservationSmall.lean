/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pushforward
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.SmallLocalClass
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects

/-!
# Functors on essentially small simplicial sets which preserve cones

Let `K` be a simplicial set which is categorically equivalent to a small quasicategory, and let `D`
be a presentable quasicategory. We show that `Fun(K, D)` is presentable, and that the functors
which send a class `W` of cones in `K` to limit cones form a small local class, if the shapes of the
cones in `W` are small quasicategories and form a small set up to isomorphism. For a quasicategory
`K` this is `SSet.conePreserving.isSmallLocalClass`.

## Main results

* `SSet.isPresentable_ihom_of_isWeakCategoricalEquivalence`
* `SSet.conePreserving.isSmallLocalClass_of_isWeakCategoricalEquivalence`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.4.19 and Section 6.2.2.
-/

public section

open CategoryTheory MonoidalClosed Opposite Simplicial

universe w v

namespace SSet

open QCat

section

variable {K A : SSet.{w + 1}} {k : K ⟶ A} [A.Quasicategory] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]
  (hk : IsWeakCategoricalEquivalence k) (D : SSet.{w + 1}) [D.Quasicategory]
  [IsPresentable.{w, w + 1} D]

include hk

omit [A.Quasicategory] in
/-- Functors from an essentially small simplicial set to a presentable quasicategory form a
presentable quasicategory. -/
theorem isPresentable_ihom_of_isWeakCategoricalEquivalence :
    IsPresentable.{w, w + 1} ((ihom K).obj D) := by
  have : IsPresentable.{w, w + 1} ((ihom A).obj D) := isPresentable_ihom A D
  exact (hk D).isPresentable_iff.1 this

/-- The functors from an essentially small simplicial set `K` to a presentable quasicategory `D`
which send a class of cones with small shapes to limit cones form a small local class of
`Fun(K, D)`, provided that the shapes form a small set up to isomorphism. -/
theorem conePreserving.isSmallLocalClass_of_isWeakCategoricalEquivalence {W : ConeClass K}
    {ι : Type v} [Small.{w} ι] (J : ι → SSet.{w + 1})
    [∀ i, (J i).Quasicategory] [∀ i, Small.{w} (Σ n : ℕ, (J i) _⦋n⦌)]
    (hW : ∀ ⦃T : SSet.{w + 1}⦄ (q : T ⟶ K), ∀ e ∈ W q, ∃ i, Nonempty (T ≅ J i)) :
    IsSmallLocalClass.{w} fun F : ((ihom K).obj D) _⦋0⦌ ↦
      PreservesCones W (ihomObj₀Equiv K D F) := by
  let B : QCat.{w + 1} := ⟨A, inferInstance⟩
  have : Small.{w} (Σ n : ℕ, B.obj _⦋n⦌) := ‹_›
  have hW' ⦃T : SSet.{w + 1}⦄ (q : T ⟶ B.obj) (e) (he : e ∈ W.map k q) :
      ∃ i, Nonempty (T ≅ J i) := by
    obtain ⟨q, e, he, -⟩ := he
    exact hW q e he
  have h := conePreserving.isSmallLocalClass (K := B) (.id B) (W := W.map k) J hW' D
  obtain ⟨E, hE⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 (hk D)
  refine Eq.mp (congrArg IsSmallLocalClass.{w} (funext fun F ↦ propext ?_)) (h.comap E.adj)
  refine (preservesCones_map_iff _).trans ?_
  have hF : ihomObj₀Equiv K D (E.hom.hom.app _ (E.inv.hom.app _ F)) =
      k ≫ ihomObj₀Equiv A D (E.inv.hom.app _ F) := by
    rw [hE]
    exact ihomObj₀Equiv_pre_app_app k _
  rw [← hF]
  have : (mapHomotopyCategory E.hom.hom).IsEquivalence :=
    ((isCategoricalEquivalence_iff_exists_equivalence _).2
      ⟨E, rfl⟩).isEquivalence_mapHomotopyCategory
  let i : HomotopyCategory.mk (E.hom.hom.app _ (E.inv.hom.app _ F)) ≅ HomotopyCategory.mk F :=
    E.adj.mapHomotopyCategory.toEquivalence.counitIso.app (HomotopyCategory.mk F)
  obtain ⟨a, ha⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨i⟩
  obtain ⟨b, hb⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨i.symm⟩
  exact ⟨.of_isEquivalence a ha, .of_isEquivalence b hb⟩

end

end SSet
