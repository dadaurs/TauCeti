/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberLimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberTerminal
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Limit
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Terminal
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SmallLimitCone
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TerminalExtension
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Small
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Small limits of commutative algebras

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory whose underlying quasicategory `C`
has small limits. We show that the quasicategory of commutative algebras in `C` has small limits,
and that the functor which sends a commutative algebra to its underlying object preserves them.

A diagram of commutative algebras can be extended by the terminal commutative algebra. This does not
change its limits, and the shape of the extended diagram has a terminal vertex.

## Main definitions

* `SSet.algebraFunctors.forget`: the underlying object of a commutative algebra.

## Main results

* `SSet.algebraFunctors.hasLimitsOfSize`: commutative algebras have small limits.
* `SSet.algebraFunctors.preservesLimitsOfSize_forget`: they are computed on underlying objects.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.2.2.5.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed

namespace SSet.algebraFunctors

section Forget

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The value of a commutative algebra at `k` lies over `k`. -/
lemma eval_comp (k : (nerve FinPointed.{u}) _⦋0⦌) : eval q k ≫ q = const k := by
  rw [Category.assoc, ihomFamily.evalAt_eq, Category.assoc, ihomFamily.ev_comp,
    lift_whiskerLeft_assoc]
  exact (congrArg (_ ≫ ·) (lift_fst _ _)).trans (comp_const _ _)

/-- **The underlying object of a commutative algebra**, as a functor to the underlying
quasicategory. -/
noncomputable def forget : algebraFunctors q ⟶ (fiber q (FinPointed.mk 1).vertex : SSet) :=
  fiber.lift _ q _ (eval_comp q _)

/-- The underlying object is the value at `⟨1⟩`. -/
@[reassoc (attr := simp)]
lemma forget_ι : forget q ≫ (fiber q _).ι = eval q (FinPointed.mk 1).vertex :=
  fiber.lift_ι _ _ _ _

end Forget

section Limits

variable {X : SSet.{max w u}} (q : X ⟶ nerve FinPointed.{max w u}) [SymmetricMonoidal q]
  [HasLimitsOfSize.{w, u} (fiber q (FinPointed.mk 1).vertex : SSet)]

/-- Every small diagram of commutative algebras has a limit, computed on underlying objects. -/
private lemma exists_isLimitCone_forget (K : SSet.{w})
    (d : (uliftFunctor.{u}.obj K).op ⟶ algebraFunctors q) :
    ∃ χ : (join (uliftFunctor.{u}.obj K) Δ[0]).op ⟶ algebraFunctors q,
      opFunctor.map (join.inl _ _) ≫ χ = d ∧ IsLimitCone χ ∧ IsLimitCone (χ ≫ forget q) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨T, hT, hT'⟩ := exists_isTerminalVertex (q := q)
    (HasLimitsOfSize.exists_isTerminalVertex.{w, u})
  refine hT.exists_isLimitCone_comp (forget q) (IsTerminalVertexOver.isTerminalVertex_fiber ?_)
    (fun e ↦ ?_) d
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (forget_ι q) (op ⦋0⦌)) T
    have h' := hT' (FinPointed.mk 1).vertex
    rwa [← h] at h'
  have hx : leftAnodyneExtensions (const (yonedaEquiv (join.inl Δ[0] (uliftFunctor.{u}.obj K))) :
      Δ[0] ⟶ _) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact join.leftAnodyneExtensions_inl _
  have := IsWeaklyContractible.of_leftAnodyneExtensions_const hx
  have := small_sigma_uliftFunctor.{w, w, u} K
  obtain ⟨χ, h, hχ, hχ'⟩ := exists_isLimitCone (HasLimitsOfSize.hasLimitCones.{w, u} _) hx e
  exact ⟨χ, h, hχ, isLimitCone_of_comp_fiber_ι q (by
    rw [Category.assoc, forget_ι]
    exact hχ' _)⟩

/-- **Commutative algebras have small limits** if the underlying quasicategory has. -/
theorem hasLimitsOfSize : HasLimitsOfSize.{w, u} (algebraFunctors q : SSet) :=
  hasLimitsOfSize_of_hasLimitCones fun K ↦ hasLimitCones_iff.2 fun d ↦
    (exists_isLimitCone_forget q K d).imp fun _ h ↦ ⟨h.1, h.2.1⟩

/-- **Small limits of commutative algebras are computed on underlying objects.** -/
theorem preservesLimitsOfSize_forget : PreservesLimitsOfSize.{w, u} (forget q) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  exact preservesLimitsOfSize_of_exists_isLimitCone_comp _ (exists_isLimitCone_forget q)

end Limits

end SSet.algebraFunctors
