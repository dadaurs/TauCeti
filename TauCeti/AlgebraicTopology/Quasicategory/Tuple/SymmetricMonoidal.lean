/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.InfinityOperad
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Product
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.SymmetricMonoidal

/-!
# The symmetric monoidal quasicategory of correspondences

Let `(C, E)` be a geometric setup such that `C` has finite products. Then
`Corr(C, E)^⊗ ⟶ N(Fin_*)` is a symmetric monoidal quasicategory
(`SSet.corrOperad.symmetricMonoidal_proj`): it is an `∞`-operad and a coCartesian fibration. The
transport along `α : ⟨n⟩ ⟶ ⟨m⟩` sends a tuple `(Xⱼ)` to `(∏_{α(j) = i} Xⱼ)ᵢ`, so that the tensor
product of correspondences is given by the product of `C`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

public section

universe u

open Simplicial

namespace SSet.corrOperad

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} [Quasicategory C]

/-- **Correspondences form a symmetric monoidal quasicategory**: for a geometric setup `(C, E)`
such that `C` has finite products, `Corr(C, E)^⊗ ⟶ N(Fin_*)` is a symmetric monoidal
quasicategory (Heyer–Mann, Proposition 2.3.3). -/
theorem symmetricMonoidal_proj [HasFiniteProducts C] (hE : IsGeometricSetup C E) :
    SymmetricMonoidal (proj C E) :=
  haveI := infinityOperad hE
  haveI := hasSegalEquivalences_proj hE
  haveI := coCartesianFibration_proj hE
  InfinityOperad.symmetricMonoidal

end SSet.corrOperad
