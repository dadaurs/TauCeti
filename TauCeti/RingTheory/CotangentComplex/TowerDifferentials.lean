/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# The transitivity sequence of differentials

We package the ordinary transitivity sequence of Kähler differentials as a short complex.
The sequence is split short exact when the upper map is formally smooth.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.tensorDifferentials

variable (A S T : Type u) [CommRing A] [CommRing S] [CommRing T]
  [Algebra A S] [Algebra A T] [Algebra S T] [IsScalarTower A S T]

/-- The ordinary transitivity sequence over the top ring, before extension of scalars. -/
@[expose] def kaehlerTower : ShortComplex (ModuleCat.{u} T) :=
  ShortComplex.moduleCatMk (KaehlerDifferential.mapBaseChange A S T)
    (KaehlerDifferential.map A S T T)
    (KaehlerDifferential.exact_mapBaseChange_map A S T).linearMap_comp_eq_zero

lemma kaehlerTower_exact : (kaehlerTower A S T).Exact :=
  ModuleCat.shortComplex_exact _ (KaehlerDifferential.exact_mapBaseChange_map A S T)

instance kaehlerTower_epi : Epi (kaehlerTower A S T).g :=
  (ModuleCat.epi_iff_surjective _).mpr (KaehlerDifferential.map_surjective A S T)

/-- Jacobi–Zariski gives injectivity on the left as soon as `H₁(L_(T/S))` vanishes. -/
lemma kaehlerTower_shortExact [Subsingleton (Algebra.H1Cotangent S T)] :
    (kaehlerTower A S T).ShortExact :=
  ShortComplex.ShortExact.mk' (kaehlerTower_exact A S T)
    ((ModuleCat.mono_iff_injective _).mpr (injective_mapBaseChange_of_subsingleton_h1Cotangent
      A S T)) inferInstance

/-- A splitting of the ordinary transitivity sequence for a formally smooth upper map. -/
def kaehlerTowerSplitting [Algebra.FormallySmooth S T] :
    (kaehlerTower A S T).Splitting :=
  let h := KaehlerDifferential.exists_retraction_mapBaseChange A S T
  ShortComplex.Splitting.ofExactOfRetraction _ (kaehlerTower_exact A S T)
    (ModuleCat.ofHom h.choose) (ModuleCat.hom_ext h.choose_spec) inferInstance

end TauCeti.tensorDifferentials
