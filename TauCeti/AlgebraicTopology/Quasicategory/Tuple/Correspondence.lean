/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.GeometricSetup
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Base
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Quasicategory
public import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Correspondences of tuples

Let `E` be a geometric setup on a quasicategory `C`. The total space of the `∞`-operad of
correspondences in `(C, E)` is `SSet.corrOperad C E`, the quasicategory of correspondences in the
geometric setup of finite tuples of objects of `C`: its objects are the finite tuples of objects of
`C`, and a map from `(x₁, …, xₘ)` to `(y₁, …, yₙ)` over a map `α : ⟨m⟩ ⟶ ⟨n⟩` of finite pointed
sets consists of objects `wⱼ` with maps `wⱼ ⟶ xᵢ` for `α i = j` and maps `wⱼ ⟶ yⱼ` in `E`.
The projection `SSet.corrOperad.proj` to the nerve of the category of finite pointed sets is an
inner fibration.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 2.3.2.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial TauCeti

namespace SSet

variable (C : SSet.{u}) (E : Set (C _⦋1⦌))

/-- The total space of the `∞`-operad of correspondences: correspondences of finite tuples of
objects of `C`, whose second leg lies over an isomorphism of finite pointed sets and has its
components in `E`. -/
abbrev corrOperad : SSet.{u} := corr (tuple C) (tuple.edges E)

namespace corrOperad

/-- The projection from correspondences of tuples to finite pointed sets. It sends a span
`x ⟵ w ⟶ y` to the map of pointed sets underlying `w ⟶ x`, composed with the isomorphism
underlying `w ⟶ y`. -/
noncomputable def proj : corrOperad C E ⟶ nerve FinPointed.{u} :=
  corr.toNerve (tuple.proj C) fun _ he ↦ he.1

variable {C E} [Quasicategory C]

/-- Correspondences of tuples form a quasicategory. -/
theorem quasicategory (hE : IsGeometricSetup C E) : Quasicategory (corrOperad C E) :=
  corr.quasicategory (tuple.isGeometricSetup_edges hE)

/-- The projection from correspondences of tuples to finite pointed sets is an inner fibration. -/
theorem innerFibration_proj (hE : IsGeometricSetup C E) : InnerFibration (proj C E) :=
  haveI := quasicategory hE
  inferInstance

end corrOperad

end SSet
