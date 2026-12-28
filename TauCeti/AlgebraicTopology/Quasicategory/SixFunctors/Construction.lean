/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesianDual
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Construction
public import TauCeti.AlgebraicTopology.Quasicategory.SixFunctors.Segal
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.MixedBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OppositeBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ExceptionalPushforward
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.SegalTransfer
import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.SegalIndependence
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Factorization
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.FiniteLimits
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Truncated

/-!
# Construction of three-functor formalisms

Let `(C, E)` be a geometric setup and `D` a functor from `C.op` to symmetric monoidal
quasicategories. The tensor products and the pullback functors `f^*` of `D` are encoded by a
Cartesian fibration `p` over the category of tuples `tuple C`, whose fibre over a tuple
`(x_1, …, x_n)` is the product of the `D(x_i)`. Let `I` and `P` be a suitable decomposition of `E`:
every map in `E` is a map in `I` followed by a map in `P`. Suppose that

* for `j` in `I` the functor `j^*` has a left adjoint `j_!`, which satisfies base change and the
  projection formula;
* for `f` in `P` the functor `f^*` has a right adjoint `f_*`, which satisfies base change and the
  projection formula;
* for a pullback square with sides `j` in `I` and `f` in `P` the map `j_! f'_* ⟶ f_* j'_!` is an
  equivalence.

Then `D` extends to a three-functor formalism on `(C, E)` in which the exceptional pushforward is
`j_!` for `j` in `I` and `f_*` for `f` in `P`. This is Proposition 3.3.3 of Heyer and Mann, who
attribute it to Mann and to Liu and Zheng. We assume that `C` has a terminal object, besides
pullbacks, so that the category of tuples has pullbacks.

The conditions on left adjoints are the conditions on right adjoints for the opposite of `p`. The
conditions on right adjoints are stated for the coCartesian fibration dual to `p`, and the third one
for the extension of `p` to the correspondences with second leg in `I`.

The proof applies the construction of fibrations over correspondences to the base `tuple C` and the
classes of maps of tuples with components in `E`, `I` and `P`.

## Main definitions

* `SSet.IsSuitableDecomposition E I P`: suitable decompositions.

## Main statements

* `SSet.IsSuitableDecomposition.edges`: a suitable decomposition induces one on tuples.
* `SSet.exists_threeFunctorFormalism`: the construction theorem. The form in terms of adjunctions is
  `SSet.exists_threeFunctorFormalism_adjunction`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 3.3.2 and
  Proposition 3.3.3.
* L. Mann, *A p-Adic 6-Functor Formalism in Rigid-Analytic Geometry*, Proposition A.5.10.
* Y. Liu, W. Zheng, *Enhanced six operations and base change theorem for higher Artin stacks*.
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

/-- A **suitable decomposition** of the class `E`: geometric setups `I` and `P` contained in `E`
such that every edge in `E` is an edge in `I` followed by an edge in `P`, and every edge in both `I`
and `P` is truncated. -/
structure IsSuitableDecomposition (E I P : Set (C _⦋1⦌)) : Prop where
  /-- The class `I` is a geometric setup. -/
  isGeometricSetup_left : IsGeometricSetup C I
  /-- The class `P` is a geometric setup. -/
  isGeometricSetup_right : IsGeometricSetup C P
  left_subset : I ⊆ E
  right_subset : P ⊆ E
  /-- Every edge in `E` is an edge in `I` followed by an edge in `P`. -/
  exists_factorization ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z) : m.edge ∈ E →
    ∃ (y : C _⦋0⦌) (i : C.Edge x y) (p : C.Edge y z), Nonempty (Edge.CompStruct i p m) ∧
      i.edge ∈ I ∧ p.edge ∈ P
  /-- Every edge in `I` and `P` is truncated. -/
  exists_mem_truncatedEdges : ∀ e ∈ P ∩ I, ∃ l, e ∈ truncatedEdges C l

/-- A suitable decomposition of `E` induces one of the maps of tuples with components in `E`. -/
theorem IsSuitableDecomposition.edges (h : IsSuitableDecomposition E I P)
    (hC : IsGeometricSetup C Set.univ) (ht : ∃ x, C.IsTerminalVertex x) :
    IsSuitableDecomposition (tuple.edges E) (tuple.edges I) (tuple.edges P) where
  isGeometricSetup_left := tuple.isGeometricSetup_edges h.isGeometricSetup_left
  isGeometricSetup_right := tuple.isGeometricSetup_edges h.isGeometricSetup_right
  left_subset := tuple.edges_mono h.left_subset
  right_subset := tuple.edges_mono h.right_subset
  exists_factorization := tuple.exists_factorization_edges h.exists_factorization
  exists_mem_truncatedEdges _ he := tuple.exists_mem_truncatedEdges_of_mem_edges hC ht
    (h.isGeometricSetup_right.inter h.isGeometricSetup_left) h.exists_mem_truncatedEdges
    ⟨he.1.1, fun a ha ↦ ⟨he.1.2 a ha, he.2.2 a ha⟩⟩

namespace tuple

variable {X : SSet.{u}} {p : X ⟶ tuple C} [CartesianFibration p]

/-- If the pullback functors along `I` have left adjoints which satisfy base change and the
projection formula, then the pullback functors along maps of tuples with components in `I` have left
adjoints which satisfy base change. -/
theorem hasExceptionalPushforward (hI : IsGeometricSetup C I)
    (H : SatisfiesProjectionFormula (opFunctor.map p) I) :
    HasExceptionalPushforward p (edges I) :=
  .of_op (fun _ hf ↦ H.hasCartesianLifts_edges hI hf)
    fun _ hf _ hfg ↦ H.satisfiesPullbackBaseChange hI hf hfg

end tuple

/-- **The construction theorem for three-functor formalisms.** Let `p` be a Cartesian fibration over
the tuples of objects of `C`, whose fibre over a tuple is the product of the fibres over its
entries, and let `I` and `P` be a suitable decomposition of `E`. Suppose that the pullback functors
along `I` have left adjoints, and those along `P` right adjoints, which satisfy base change and the
projection formula, and that the former commute with the latter. Then there is a three-functor
formalism on `(C, E)` with the same values and the same pullback functors as `p`, whose exceptional
pushforward functors are the left adjoints for maps in `I` and the right adjoints for maps in
`P`. -/
theorem exists_threeFunctorFormalism (hC : IsGeometricSetup C Set.univ)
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
      ∀ {A : SSet.{u}} (f : (tuple C) _⦋1⦌) (u : A ⟶ (fiber p ((tuple C).δ 1 f) : SSet))
        (v : A ⟶ (fiber p ((tuple C).δ 0 f) : SSet)),
        (IsPullbackFamily p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι) →
          IsPushforward D.proj (corr.contravariantEdge (tuple.isGeometricSetup_edges hE) f)
            (v ≫ e _ ≫ (fiber D.proj _).ι) (u ≫ e _ ≫ (fiber D.proj _).ι)) ∧
        (∀ hf : f ∈ tuple.edges I, IsPushforward p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι) →
          IsPushforward D.proj (corr.covariantEdge (tuple.isGeometricSetup_edges hE)
              (tuple.edges_mono h.left_subset hf))
            (u ≫ e _ ≫ (fiber D.proj _).ι) (v ≫ e _ ≫ (fiber D.proj _).ι)) ∧
        (∀ hf : f ∈ tuple.edges P, IsPullbackFamily (coCartesianDual.proj p) (opObjEquiv.symm f)
            (v ≫ coCartesianDual.fiberMap p _ ≫ (fiber _ _).ι)
            (u ≫ coCartesianDual.fiberMap p _ ≫ (fiber _ _).ι) →
          IsPushforward D.proj (corr.covariantEdge (tuple.isGeometricSetup_edges hE)
              (tuple.edges_mono h.right_subset hf))
            (u ≫ e _ ≫ (fiber D.proj _).ι) (v ≫ e _ ≫ (fiber D.proj _).ι)) := by
  have hT := h.edges hC ht
  have hI := h.isGeometricSetup_left
  have hI' := tuple.isGeometricSetup_edges hI
  have hE' := tuple.isGeometricSetup_edges hE
  have H₁ := tuple.hasExceptionalPushforward hI H
  have := H₁.coCartesianFibration_unfurlProj
  have H₂ := tuple.hasProperPushforward hI (coCartesianDual.isPullback_proj hI' p) hC ht
    h.isGeometricSetup_right H' hcomm
  obtain ⟨Y, π, hπ, e, he, he'⟩ := H₁.exists_coCartesianFibration_corr
    (tuple.isGeometricSetup_univ hC ht) hE' hT.isGeometricSetup_right hI' hT.right_subset
    hT.left_subset hT.exists_mem_truncatedEdges hT.exists_factorization H₂
  let D : ThreeFunctorFormalism hE :=
    { total := Y
      proj := π
      operadicCoCartesianFibration := by
        have := corrOperad.infinityOperad hE
        refine { toCoCartesianFibration := hπ, isSegalAlong := fun {n y} L ↦ ?_ }
        obtain ⟨a, rfl⟩ := (corr.objEquiv hE').symm.surjective y
        obtain ⟨m, ⟨s⟩⟩ := tuple.exists_entries a
        obtain rfl : m = n := by
          have := (s.inertProjectionLifts hE).app_eq.symm.trans L.app_eq
          exact nerveEquiv.symm.injective this
        have hs : IsSegalAlong π (s.inertProjectionLifts hE).edge :=
          corr.isSegalAlong_of_coCartesianDual hE' he (fun f u v ↦ (he' f u v).1) s.edge
            (H'.isSegalTuple s)
        exact (s.inertProjectionLifts hE).isSegalAlong L hs }
  refine ⟨D, e, he, fun f u v ↦ ⟨(he' f u v).1, (he' f u v).2.1, fun hf hf' ↦ ?_⟩⟩
  have := coCartesianDual.isPullbackFamily_unfurlProj hI' hf'
  simp only [Category.assoc, coCartesianDual.fiberMap_ι_toUnfurl] at this
  exact (he' f u v).2.2 hf this

end SSet
