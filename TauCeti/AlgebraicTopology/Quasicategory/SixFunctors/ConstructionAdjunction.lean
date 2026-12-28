/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SixFunctors.Construction
public import TauCeti.AlgebraicTopology.Quasicategory.SixFunctors.Tensor
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ActionAdjunction
import TauCeti.CategoryTheory.Bicategory.Adjunction.OfIso

/-!
# The adjunctions in the construction theorem for three-functor formalisms

Let `I` and `P` be a suitable decomposition of `E`. The construction theorem
`SSet.exists_threeFunctorFormalism` gives a three-functor formalism on `(C, E)` with prescribed
tensor products and pullback functors. We show that the exceptional pushforward functors of this
formalism are determined by adjunctions: `j_!` is left adjoint to `j^*` for `j` in `I`, and `f_!` is
right adjoint to `f^*` for `f` in `P`. This is the form in which Heyer and Mann state the theorem.

A three-functor formalism with these properties is a six-functor formalism as soon as the tensor
products and the pullback functors have right adjoints, and `f_!` has one for `f` in `P`.

## Main statements

* `SSet.exists_threeFunctorFormalism_adjunction`: the construction theorem.
* `SSet.ThreeFunctorFormalism.isSixFunctorFormalism_of_isSuitableDecomposition`: the criterion for
  six-functor formalisms.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti

namespace SSet

-- This instance leaves the `∞`-operad undetermined, which makes instance search for the other
-- kinds of fibrations very slow.
attribute [-instance] OperadicCoCartesianFibration.toCoCartesianFibration

open tuple (SatisfiesProjectionFormula)

variable {C : SSet.{u}} [Quasicategory C] {E I P : Set (C _⦋1⦌)}

/-- **The construction theorem for three-functor formalisms**, in terms of adjunctions. Let `p` be a
Cartesian fibration over the tuples of objects of `C`, whose fibre over a tuple is the product of
the fibres over its entries, and let `I` and `P` be a suitable decomposition of `E`. Suppose that
the pullback functors along `I` have left adjoints, and those along `P` right adjoints, which
satisfy base change and the projection formula, and that the former commute with the latter. Then
there is a three-functor formalism on `(C, E)` with the same values and the same pullback functors
as `p`, such that `j_!` is left adjoint to `j^*` for all `j` in `I` and `f_!` is right adjoint to
`f^*` for all `f` in `P`. -/
theorem exists_threeFunctorFormalism_adjunction (hC : IsGeometricSetup C Set.univ)
    (ht : ∃ x, C.IsTerminalVertex x) (hE : IsGeometricSetup C E) (h : IsSuitableDecomposition E I P)
    {X : SSet.{u}} (p : X ⟶ tuple C) [CartesianFibration p]
    (H : SatisfiesProjectionFormula (opFunctor.map p) I)
    (H' : SatisfiesProjectionFormula (coCartesianDual.proj p) P)
    (hcomm : ∀ {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
      (hi : (square.edgeFst σ 1).edge ∈ I), (square.edgeSnd σ 1).edge ∈ P →
        PushforwardPreservesCartesian (corr.unfurlProj p (tuple.edges I))
          (corr.mixedSquare (tuple.isGeometricSetup_edges h.isGeometricSetup_left)
            ((tuple.isGeometricSetupHom_single I).isPullbackSquare hσ hi)
            (tuple.edgeFst_comp_single_mem_edges hi))) :
    ∃ (D : ThreeFunctorFormalism hE)
      (e : ∀ a : (tuple C) _⦋0⦌, (fiber p a : SSet) ⟶ (D.tupleObj a).obj),
      (∀ a, QCat.IsCategoricalEquivalence (X := ⟨(fiber p a : SSet), inferInstance⟩)
        (Y := D.tupleObj a) (ObjectProperty.homMk (e a))) ∧
      (∀ {A : SSet.{u}} (f : (tuple C) _⦋1⦌) (u : A ⟶ (fiber p ((tuple C).δ 1 f) : SSet))
        (v : A ⟶ (fiber p ((tuple C).δ 0 f) : SSet)),
        IsPullbackFamily p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι) →
          IsPushforward D.proj (corr.contravariantEdge (tuple.isGeometricSetup_edges hE) f)
            (v ≫ e _ ≫ (fiber D.proj _).ι) (u ≫ e _ ≫ (fiber D.proj _).ι)) ∧
      (∀ {x y : C _⦋0⦌} (j : C.Edge x y) (hj : j.edge ∈ I),
        Nonempty (Bicategory.Adjunction (D.exceptionalPushforward j (h.left_subset hj))
          (D.pullback j))) ∧
      ∀ {x y : C _⦋0⦌} (f : C.Edge x y) (hf : f.edge ∈ P),
        Nonempty (Bicategory.Adjunction (D.pullback f)
          (D.exceptionalPushforward f (h.right_subset hf))) := by
  obtain ⟨D, e, he, he'⟩ := exists_threeFunctorFormalism hC ht hE h p H H' hcomm
  have := tuple.quasicategory C
  refine ⟨D, e, he, fun f u v ↦ (he' f u v).1, fun j hj ↦ ?_, fun f hf ↦ ?_⟩
  · exact corr.nonempty_adjunction_pushforwardFunctor_pullbackFunctor
      (tuple.isGeometricSetup_edges hE) he (fun f u v ↦ (he' f u v).1) (j.map (tuple.single C)) _
      (H.hasCartesianLifts _ hj)
      fun u v ↦ (he' _ u v).2.1 ((tuple.isGeometricSetupHom_single I).mapsTo hj)
  · exact corr.nonempty_adjunction_pullbackFunctor_pushforwardFunctor
      (tuple.isGeometricSetup_edges hE) he (fun f u v ↦ (he' f u v).1) (f.map (tuple.single C)) _
      (H'.hasCartesianLifts _ hf)
      fun u v ↦ (he' _ u v).2.2 ((tuple.isGeometricSetupHom_single P).mapsTo hf)

/-- **A criterion for six-functor formalisms.** Let `D` be a three-functor formalism on `(C, E)` and
`I`, `P` a suitable decomposition of `E` such that `j_!` is left adjoint to `j^*` for `j` in `I`. If
the functors `- ⊗ N` and `f^*` have right adjoints, and `f_!` has a right adjoint for `f` in `P`,
then `D` is a six-functor formalism. -/
theorem ThreeFunctorFormalism.isSixFunctorFormalism_of_isSuitableDecomposition
    {hE : IsGeometricSetup C E} (D : ThreeFunctorFormalism hE) (h : IsSuitableDecomposition E I P)
    (hI : ∀ {x y : C _⦋0⦌} (j : C.Edge x y) (hj : j.edge ∈ I),
      Nonempty (Bicategory.Adjunction (D.exceptionalPushforward j (h.left_subset hj))
        (D.pullback j)))
    (htensor : ∀ {x : C _⦋0⦌} (N : (D.obj x).obj _⦋0⦌),
      Bicategory.IsLeftAdjoint (D.tensorRight N))
    (hpullback : ∀ {x y : C _⦋0⦌} (f : C.Edge x y), Bicategory.IsLeftAdjoint (D.pullback f))
    (hP : ∀ {x y : C _⦋0⦌} (f : C.Edge x y) (hf : f.edge ∈ P),
      Bicategory.IsLeftAdjoint (D.exceptionalPushforward f (h.right_subset hf))) :
    D.IsSixFunctorFormalism where
  isLeftAdjoint_tensorRight := htensor
  isLeftAdjoint_pullback := hpullback
  isLeftAdjoint_exceptionalPushforward f hf := by
    obtain ⟨y, i, q, ⟨c⟩, hi, hq⟩ := h.exists_factorization f hf
    obtain ⟨adj⟩ := hI i hi
    have := hP q hq
    obtain ⟨α⟩ := D.nonempty_exceptionalPushforward_comp_iso c (h.left_subset hi)
      (h.right_subset hq) hf
    exact .mk (adjunctionOfIsoLeft (adj.comp (.ofIsLeftAdjoint _)) α)

end SSet
