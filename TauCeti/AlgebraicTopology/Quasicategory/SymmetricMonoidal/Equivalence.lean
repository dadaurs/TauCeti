/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal

/-!
# Equivalences of symmetric monoidal quasicategories

By the Segal condition, a symmetric monoidal functor is an equivalence as soon as its underlying
functor is an equivalence.

## Main results

* `SSet.SymmetricMonoidalFunctor.isFiberwiseEquivalence_of_underlying`

## References

* J. Lurie, *Higher Algebra*, Remark 2.1.3.8.
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

namespace SSet

/-- A symmetric monoidal functor whose underlying functor is an equivalence induces equivalences of
all fibres. -/
theorem SymmetricMonoidalFunctor.isFiberwiseEquivalence_of_underlying {X Y : SSet.{u}}
    {p : X ⟶ nerve FinPointed.{u}} {q : Y ⟶ nerve FinPointed.{u}} [SymmetricMonoidal p]
    [SymmetricMonoidal q] (F : SymmetricMonoidalFunctor p q)
    (hF : QCat.IsCategoricalEquivalence
      (X := ⟨fiber p (FinPointed.mk 1).vertex, inferInstance⟩)
      (Y := ⟨fiber q (FinPointed.mk 1).vertex, inferInstance⟩)
      (ObjectProperty.homMk F.underlying)) :
    F.IsFiberwiseEquivalence := by
  intro s
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective s
  have h := (isSegal_iff_isSegalAlong p).1 SymmetricMonoidal.isSegal n
  exact h.isCategoricalEquivalence_fiberMap
    ((isSegal_iff_isSegalAlong q).1 SymmetricMonoidal.isSegal n) F.hom F.hom_comp
    (fun _ _ _ g hg _ ↦ F.isCoCartesian_map g hg) fun _ ↦ hF

end SSet
