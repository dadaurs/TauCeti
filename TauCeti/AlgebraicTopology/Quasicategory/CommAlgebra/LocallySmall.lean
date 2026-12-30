/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Pairs
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Completeness
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.SymmetricMonoidal
import TauCeti.CategoryTheory.Category.Pointed.Countable
import Mathlib.Basic.Countable.Small

/-!
# Local smallness of commutative algebras

The commutative algebras in a locally small symmetric monoidal quasicategory form a locally small
quasicategory, since the category of finite pointed sets is countable.

## Main results

* `SSet.algebraFunctors.isLocallySmall`: local smallness of the quasicategory of commutative
  algebras.

## References

* J. Lurie, *Higher Algebra*, Section 3.2.3.
-/

public section

universe w u

open CategoryTheory Limits Simplicial Opposite TauCeti

namespace SSet

/-- A simplicial set is locally small if the fibre of its map to a point is. -/
lemma IsLocallySmall.of_fiber_stdSimplex {E : SSet.{u}} (p : E ⟶ Δ[0]) (z : (Δ[0] : SSet) _⦋0⦌)
    [IsLocallySmall.{w} (fiber p z : SSet)] : IsLocallySmall.{w} E := by
  have h : fiber p z = ⊤ := by
    ext n x
    rw [mem_fiber_iff, stdSimplex.isTerminalObj₀.hom_ext p (const z)]
    exact iff_of_true rfl trivial
  exact (isLocallySmall_iff_of_iso (Subcomplex.eqToIso h ≪≫ Subcomplex.topIso E)).1 inferInstance

/-- **Local smallness of commutative algebras.** -/
theorem algebraFunctors.isLocallySmall {X : SSet.{max w u}} (q : X ⟶ nerve FinPointed.{max w u})
    [SymmetricMonoidal q] [IsLocallySmall.{w} (fiber q (FinPointed.mk 1).vertex : SSet)] :
    IsLocallySmall.{w} (algebraFunctors q : SSet) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := SymmetricMonoidal.isLocallySmall.{w, u} q
  have := nerve.small_sigma_of_locallySmall.{w} FinPointed.{max w u}
  have := markedFamily.isLocallySmall_fiber.{w, u} (q := q) algebraShape algebraInertEdges
    (stdSimplex.obj₀Equiv.symm 0)
  exact .of_fiber_stdSimplex (markedFamily.ι q algebraShape algebraInertEdges ≫
    ihomFamily.π q algebraShape) (stdSimplex.obj₀Equiv.symm 0)

end SSet
