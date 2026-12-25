/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Module.ProjectiveLattice
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# The rank of a finite projective lattice

Let `K` be a localization of a commutative ring `B` such that `B → K` is injective, and let `V` be a
free `K`-module. A finite projective `B`-lattice in `V` (`TauCeti.ProjectiveLattice`) has rank
`dim_K V` at every prime of `B`, also at those which do not come from `K`. For the Witt vectors
`B = W(A)` and `K = W(A)[1/p]` these are the primes that contain `p`, so the reduction `Λ ⧸ p Λ` of
a `W(A)`-lattice in `W(A)[1/p]ⁿ` has rank `n`.

## Main results

* `TauCeti.ProjectiveLattice.rankAtStalk_toSubmodule`: the rank of a lattice in `V` is the dimension
  of `V` at every prime.
-/

public section

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]

/-- **The rank of a lattice.** Let `K` be the localization of `B` at `S`, with `B → K` injective. A
lattice in a free `K`-module `V` has rank `dim_K V` at every prime of `B`. -/
theorem rankAtStalk_toSubmodule (S : Submonoid B) [IsLocalization S K] [FaithfulSMul B K]
    [Module.Free K V] (Λ : ProjectiveLattice B K V) (q : PrimeSpectrum B) :
    Module.rankAtStalk Λ.toSubmodule q = Module.finrank K V := by
  have := Module.finitePresentation_of_projective B Λ.toSubmodule
  -- The rank is locally constant, and the primes that come from `K` are dense.
  refine congrFun (DenseRange.equalizer
    (RingHom.denseRange_comap_of_injective _ (FaithfulSMul.algebraMap_injective B K))
    (Module.isLocallyConstant_rankAtStalk (M := Λ.toSubmodule)).continuous continuous_const
    (funext fun x ↦ ?_)) q
  -- At a prime of `K`, use that `V` is the base change of the lattice.
  have hV := (isLocalizedModule_iff_isBaseChange S K _).mp
    (Λ.toSubmodule.isLocalizedModule_subtype_of_span_eq_top S Λ.span_eq_top)
  have := Module.Finite.equiv hV.equiv
  have := PrimeSpectrum.nontrivial x
  exact (Module.rankAtStalk_isBaseChange hV x).symm.trans
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := V)) x)

end TauCeti.ProjectiveLattice
