/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.ParameterExtension
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.BoxExtension
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Restriction of marked mapping spaces to the simultaneous boxes

Restriction is a trivial fibration even when the diagram on a second shape
is prescribed above a subcomplex. This is the mapping space lifting statement
used to pass from one truncation level of squares to the next.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35 and diagram (5.13).
-/

open CategoryTheory MonoidalCategory MorphismProperty SSet CategoryTheory.nerve

universe u

namespace TauCeti.MarkedSSet

variable (P : Type u) [LinearOrder P] [OrderTop P] [OrderBot P] [Finite P]
  {B : SSet.{u}} (Z : MarkedSSet.{u}) [Z.toSSet.Quasicategory]

/-- Restriction from the product to the marked simultaneous boxes is a trivial
fibration of sharp mapping spaces. -/
public theorem rlp_monomorphisms_precomp_simultaneousBoxes (hz : Z.MarkedAtEquivalences) :
    (monomorphisms SSet.{u}).rlp
      (mapSharp.precomp (parameterRegionι (simultaneousBoxes P)) Z) :=
  rlp_monomorphisms_precomp_parameterRegion
    (strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_upperSetBoxNerve P))
    mem_upperSetBoxNerve_vertex (finite_boxFamily_fibers P)
    (fun _ h => anodyneExtensions_boxFamily h) Z hz

/-- The relative version, with all values prescribed over a subcomplex of a
further diagram shape. In particular this applies to the boundary of a simplex. -/
public theorem rlp_monomorphisms_precomp_simultaneousBoxes_boundary (A : B.Subcomplex)
    (hz : Z.MarkedAtEquivalences) :
    (monomorphisms SSet.{u}).rlp (mapSharp.precomp
      (parameterRegionι (boundaryRegion A (simultaneousBoxes P))) Z) :=
  rlp_monomorphisms_precomp_boundaryRegion
    (strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_upperSetBoxNerve P))
    mem_upperSetBoxNerve_vertex (finite_boxFamily_fibers P)
    (fun _ h => anodyneExtensions_boxFamily h) A Z hz

/-- **Liu–Zheng, Lemma 5.35** in the mapping space formulation. -/
public theorem isWeakHomotopyEquivalence_precomp_simultaneousBoxes
    (hz : Z.MarkedAtEquivalences) :
    IsWeakHomotopyEquivalence (mapSharp.precomp (parameterRegionι (simultaneousBoxes P)) Z) :=
  isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_precomp_simultaneousBoxes P Z hz)

end TauCeti.MarkedSSet
