/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CyclicKernel
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PadicTranslation

/-!
# Acyclicity of continuous functions for the integer lattice

In positive degrees, inflation from the smaller lattice is an isomorphism
by the surjective axis difference. Iterating reduces to the trivial group.
This is the acyclicity step in the discrete coefficient comparison of
BMS1, Lemma 7.3.
-/

public section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits

variable {p : ℕ} [Fact p.Prime] (d : ℕ) {M : Type} [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] (hp : ∀ m : M, ∃ e : ℕ, p ^ e • m = 0)

include hp in
theorem isIso_inflation_translation (n : ℕ) :
    IsIso (groupCohomology.map (dropFirst d) (tailMap p d M) (n + 1)) :=
  groupCohomology.isIso_inflation_of_surjective_difference
    (surjective_dropFirst d) (tailMap_injective p d M) (tailMap_range p d M)
    (injective_axis d) (range_axis d) (translation_difference_surjective p d M hp) n

include hp in
theorem isZero_translation_succ (n : ℕ) :
    IsZero (groupCohomology (translation p d M) (n + 1)) := by
  induction d with
  | zero => exact isZero_groupCohomology_succ_of_subsingleton _ _
  | succ d ih =>
    have := isIso_inflation_translation d hp n
    exact ih.of_iso (asIso (groupCohomology.map (dropFirst d) (tailMap p d M) (n + 1))).symm

end TauCeti.IntegerLattice
