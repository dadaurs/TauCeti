/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.SmallLimits
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPushforward

/-!
# Colimits of commutative algebras computed on underlying objects

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory and `J` a weakly contractible shape
such that `q` has fibrewise `J`-colimits. This means that the fibres of `q` have colimits of shape
`J`, which the tensor product preserves in all variables together. Examples are sifted shapes, if
the tensor product preserves colimits of these shapes in each variable. We show that the
quasicategory of commutative algebras in `C` has colimits of shape `J`, and that the functor which
sends a commutative algebra to its underlying object preserves them.

For geometric realizations, it follows that this functor satisfies the Barr–Beck condition.

## Main results

* `SSet.algebraFunctors.hasColimitsOfShapes_of_hasFiberwiseColimits`
* `SSet.algebraFunctors.preservesColimitsOfShapes_forget`
* `SSet.algebraFunctors.isEquivalence_of_map_forget`: the functor to underlying objects is
  conservative.
* `SSet.algebraFunctors.isBarrBeck_forget`

## References

* J. Lurie, *Higher Algebra*, Proposition 3.2.3.1 and Corollary 3.2.3.2.
-/

public section

universe w u

open CategoryTheory Simplicial Opposite TauCeti

namespace SSet.algebraFunctors

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u}) [SymmetricMonoidal q]

/-- **The functor to underlying objects is conservative.** -/
theorem isEquivalence_of_map_forget {A B : (algebraFunctors q) _⦋0⦌} (e : Edge A B)
    (h : (e.map (forget q)).IsEquivalence) : e.IsEquivalence := by
  refine isEquivalence_of_evalAt_one e ((Edge.isEquivalence_iff_of_edge_eq ?_).1
    (h.map (fiber q (FinPointed.mk 1).vertex).ι))
  rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, forget_ι]

variable {q} {ι : Type w} {J : ι → SSet.{u}} [∀ i, IsWeaklyContractible (J i)]

private lemma exists_isColimitCocone_forget {J : SSet.{u}} [IsWeaklyContractible J]
    (hq : HasFiberwiseColimits J q) (d : J ⟶ algebraFunctors q) :
    ∃ ψ : join J Δ[0] ⟶ algebraFunctors q, join.inl _ _ ≫ ψ = d ∧ IsColimitCocone ψ ∧
      IsColimitCocone (ψ ≫ forget q) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨ψ, hd, hψ, -, h⟩ := markedFamily.exists_isColimitCocone_evalAt hq
    (z := stdSimplex.obj₀Equiv.symm 0) d (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨ψ, hd, hψ, isColimitCocone_of_comp_fiber_ι (by
    rw [Category.assoc, forget_ι]
    exact h _)⟩

/-- **Commutative algebras have the weakly contractible colimits** which exist fibrewise. -/
theorem hasColimitsOfShapes_of_hasFiberwiseColimits (hq : ∀ i, HasFiberwiseColimits (J i) q) :
    HasColimitsOfShapes J (algebraFunctors q) := fun i d ↦
  (exists_isColimitCocone_forget (hq i) d).imp fun _ h ↦ ⟨h.1, h.2.1⟩

/-- **The functor to underlying objects preserves the weakly contractible colimits** which exist
fibrewise. -/
theorem preservesColimitsOfShapes_forget (hq : ∀ i, HasFiberwiseColimits (J i) q) :
    PreservesColimitsOfShapes J (forget q) := fun i φ hφ ↦ by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨ψ, hd, hψ, h⟩ := exists_isColimitCocone_forget (hq i) (join.inl _ _ ≫ φ)
  exact hψ.comp_of_comp hφ hd h

/-- **Monadicity of commutative algebras.** If `q` has fibrewise realizations, then the functor
from commutative algebras to underlying objects satisfies the Barr–Beck condition. -/
theorem isBarrBeck_forget (hq : HasFiberwiseRealizations q) : IsBarrBeck (forget q) where
  isEquivalence_of_map _ _ := isEquivalence_of_map_forget q
  exists_isColimitCocone d _ :=
    hasColimitsOfShapes_of_hasFiberwiseColimits (fun _ : PUnit.{1} ↦ hq) ⟨⟩ d
  isColimitCocone_comp φ _ :=
    preservesColimitsOfShapes_forget (fun _ : PUnit.{1} ↦ hq) ⟨⟩ φ

end SSet.algebraFunctors
