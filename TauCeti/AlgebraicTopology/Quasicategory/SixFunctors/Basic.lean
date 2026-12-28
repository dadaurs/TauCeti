/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Action
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.CoCartesianFibration
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.CommAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.InfinityOperad
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Square

/-!
# Three-functor formalisms

Let `(C, E)` be a geometric setup. A *three-functor formalism* on `(C, E)` is a lax symmetric
monoidal functor from the correspondences `Corr(C, E)` to the `∞`-category of `∞`-categories with
its products. Equivalently, it is a functor from `Corr(C, E)^⊗` to `Cat∞` which satisfies the Segal
condition, or a coCartesian fibration of `∞`-operads over `Corr(C, E)^⊗`. The last form does not
mention `Cat∞`, and it is our definition (`SSet.ThreeFunctorFormalism`).

The fibre `D(x)` over an object `x` of `C` is the `∞`-category of sheaves on `x`. A map `f : x ⟶ y`
of `C` gives the correspondence `y ⟵ x ⟶ x` and the pullback functor `f^* : D(y) ⟶ D(x)`. If `f` is
in `E`, the correspondence `x ⟵ x ⟶ y` gives the exceptional pushforward `f_! : D(x) ⟶ D(y)`. The
object `x` is a commutative algebra in `Corr(C, E)^⊗` (`SSet.corrOperad.commAlgebra`), which gives
the tensor product of `D(x)`; see `TauCeti.AlgebraicTopology.Quasicategory.SixFunctors.Tensor`.

## Main definitions

* `SSet.ThreeFunctorFormalism hE`: three-functor formalisms on `(C, E)`.
* `SSet.ThreeFunctorFormalism.obj`: the quasicategory `D(x)`.
* `SSet.ThreeFunctorFormalism.pullback`, `SSet.ThreeFunctorFormalism.exceptionalPushforward`: the
  functors `f^*` and `f_!`.

## Main results

* `SSet.ThreeFunctorFormalism.nonempty_pullback_comp_iso`,
  `SSet.ThreeFunctorFormalism.nonempty_exceptionalPushforward_comp_iso`: the functors `f^*` and
  `f_!`   are functorial in `f`.
* `SSet.ThreeFunctorFormalism.nonempty_baseChange_iso`: base change `g^* f_! ≃ f'_! g'^*`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Section 3.1.
* J. Lurie, *Higher Algebra*, Propositions 2.1.2.12 and 2.4.2.5.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TauCeti

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- A **three-functor formalism** on the geometric setup `(C, E)`: a coCartesian fibration of
`∞`-operads over `Corr(C, E)^⊗`. It is the unstraightening of a lax symmetric monoidal functor from
`Corr(C, E)` to `∞`-categories. -/
structure ThreeFunctorFormalism (hE : IsGeometricSetup C E) where
  /-- The total simplicial set. -/
  total : SSet.{u}
  /-- The projection to the correspondences of tuples. -/
  proj : total ⟶ corrOperad C E
  /-- The projection is a coCartesian fibration which satisfies the Segal condition. -/
  operadicCoCartesianFibration :
    haveI := corrOperad.infinityOperad hE
    OperadicCoCartesianFibration (corrOperad.proj C E) proj

namespace ThreeFunctorFormalism

variable {hE : IsGeometricSetup C E} (D : ThreeFunctorFormalism hE)

instance : CoCartesianFibration D.proj :=
  haveI := corrOperad.infinityOperad hE
  D.operadicCoCartesianFibration.toCoCartesianFibration

/-! ### The functors on tuples -/

section tuple

/-- The value of a three-functor formalism on a tuple of objects. By the Segal condition it is the
product of the values on the entries. -/
abbrev tupleObj (a : (tuple C) _⦋0⦌) : QCat.{u} :=
  corr.fiberObj (tuple.isGeometricSetup_edges hE) D.proj a

/-- The pullback functor along a map of tuples. For the map from `x` to the constant tuple `(x, x)`
this is the tensor product of `D(x)`. -/
noncomputable abbrev tuplePullback {a b : (tuple C) _⦋0⦌} (f : (tuple C).Edge a b) :
    D.tupleObj b ⟶ D.tupleObj a :=
  corr.pullbackFunctor (tuple.isGeometricSetup_edges hE) D.proj f

/-- The exceptional pushforward functor along a map of tuples which lies over an isomorphism of
finite pointed sets and has its components in `E`. -/
noncomputable abbrev tuplePushforward {a b : (tuple C) _⦋0⦌} (f : (tuple C).Edge a b)
    (hf : f.edge ∈ tuple.edges E) : D.tupleObj a ⟶ D.tupleObj b :=
  corr.pushforwardFunctor (tuple.isGeometricSetup_edges hE) D.proj f hf

end tuple

/-! ### The functors on objects -/

section single

variable {x y z : C _⦋0⦌}

/-- The quasicategory `D(x)` of sheaves on an object `x`. -/
abbrev obj (x : C _⦋0⦌) : QCat.{u} := D.tupleObj ((tuple.single C).app _ x)

/-- The **pullback** functor `f^* : D(y) ⟶ D(x)` along a map `f : x ⟶ y`. -/
noncomputable def pullback (f : C.Edge x y) : D.obj y ⟶ D.obj x :=
  D.tuplePullback (f.map (tuple.single C))

/-- The **exceptional pushforward** functor `f_! : D(x) ⟶ D(y)` along a map `f : x ⟶ y` in `E`. -/
noncomputable def exceptionalPushforward (f : C.Edge x y) (hf : f.edge ∈ E) : D.obj x ⟶ D.obj y :=
  D.tuplePushforward (f.map (tuple.single C)) ((tuple.isGeometricSetupHom_single E).mapsTo hf)

/-- Pullback along the identity is the identity. -/
theorem nonempty_pullback_id_iso (x : C _⦋0⦌) : Nonempty (D.pullback (Edge.id x) ≅ 𝟙 _) := by
  rw [pullback, Edge.map_id]
  exact corr.nonempty_pullbackFunctor_id_iso _ _ _

/-- **Functoriality of pullback**: `(g ∘ f)^* ≃ f^* ∘ g^*`. -/
theorem nonempty_pullback_comp_iso {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (c : Edge.CompStruct f g h) :
    Nonempty (D.pullback g ≫ D.pullback f ≅ D.pullback h) :=
  corr.nonempty_pullbackFunctor_comp_iso _ _ (c.map _)

/-- **Functoriality of exceptional pushforward**: `(g ∘ f)_! ≃ g_! ∘ f_!`. -/
theorem nonempty_exceptionalPushforward_comp_iso {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (c : Edge.CompStruct f g h) (hf : f.edge ∈ E) (hg : g.edge ∈ E) (hh : h.edge ∈ E) :
    Nonempty (D.exceptionalPushforward f hf ≫ D.exceptionalPushforward g hg ≅
      D.exceptionalPushforward h hh) :=
  corr.nonempty_pushforwardFunctor_comp_iso _ _ (c.map _) _ _ _

/-- **Proper base change**: for a pullback square with edges `f : x ⟶ y` in `E`, `g : y' ⟶ y`,
`f' : x' ⟶ y'` and `g' : x' ⟶ x`, one has `g^* f_! ≃ f'_! g'^*`. -/
theorem nonempty_baseChange_iso {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    (hf : (square.edgeFst σ 1).edge ∈ E) (hf' : (square.edgeFst σ 0).edge ∈ E) :
    Nonempty (D.exceptionalPushforward (square.edgeFst σ 1) hf ≫
        D.pullback (square.edgeSnd σ 1) ≅
      D.pullback (square.edgeSnd σ 0) ≫ D.exceptionalPushforward (square.edgeFst σ 0) hf') :=
  corr.nonempty_baseChange_iso _ _ ((tuple.isGeometricSetupHom_single E).isPullbackSquare hσ hf)
    (square.edgeFst_comp_edge _ _ _) (square.edgeSnd_comp_edge _ _ _)
    (square.edgeFst_comp_edge _ _ _) (square.edgeSnd_comp_edge _ _ _)
    ((tuple.isGeometricSetupHom_single E).mapsTo hf)
    ((tuple.isGeometricSetupHom_single E).mapsTo hf')

end single

end ThreeFunctorFormalism

end SSet
