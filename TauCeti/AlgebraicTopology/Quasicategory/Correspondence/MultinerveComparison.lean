/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.GridComparison
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.MultinerveGluing

/-!
# Diagrams on correspondences from a factorization of the class of edges

Let `C` be a quasicategory with pullbacks and `E` a geometric setup such that every edge in `E` is
an edge in `I` followed by an edge in `P`. Consider the cartesian multinerve of `C` with the
directions given by `P`, by `I`, and by all edges, where the last direction is reversed. Composition
of the first two directions gives a map to the correspondences in `C` with second leg in `E`: it
sends a multigrid `F` to the interval diagram `[i, j] ↦ F(i, i, j)`. We prove that this map is a
weak categorical equivalence (`SSet.weakCategoricalEquivalences_multinerveToCorr`), provided that
edges in `P ∩ I` are truncated. It is the composite of the gluing theorem for multinerves and the
comparison of square grids with correspondences.

This is the form in which the gluing theorem is applied to construct functors on correspondences: a
functor on `corr C E` is the same as a functor on the multinerve, where edges in `P` and in `I` act
separately.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Theorems 4.27
  and 5.4.
* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite TauCeti

namespace SSet

variable (C : SSet.{u}) [Quasicategory C] (P I : Set (C _⦋1⦌)) {E : Set (C _⦋1⦌)}

/-- The cartesian multigrids in `C` in the directions of `P`, of `I`, and of all edges, with the
last direction reversed. -/
abbrev factorizationMultinerve : SSet.{u} :=
  cartesianMultinerve C
    (fun i : Option (Option PUnit.{u + 1}) ↦ i.elim P fun j ↦ j.elim I fun _ ↦ Set.univ)
    (some '' (some '' Set.univ))

variable {C P I} (hC : IsGeometricSetup C Set.univ) (hE : IsGeometricSetup C E) (hPE : P ⊆ E)
  (hIE : I ⊆ E)

/-- The correspondences given by a cartesian multigrid in the directions of `P`, `I` and all edges:
the interval `[i, j]` is sent to the value at `(i, i, j)`. -/
def multinerveToCorr : factorizationMultinerve C P I ⟶ corr C E :=
  cartesianMultinerveDiagonal Set.univ (fun _ ↦ Set.univ) hC hE hPE hIE ≫ corr.ofCartesianGrid C E

include hC in
/-- **Gluing for correspondences.** Let `C` be a quasicategory with pullbacks and let `P` and `I` be
geometric setups contained in a geometric setup `E`, such that every edge in `E` is an edge in `I`
followed by an edge in `P`, and every edge in `P ∩ I` is truncated. Then the map from the cartesian
multinerve in the directions of `P`, `I` and all edges to the correspondences with second leg in `E`
is a weak categorical equivalence. -/
theorem weakCategoricalEquivalences_multinerveToCorr (hP : IsGeometricSetup C P)
    (hI : IsGeometricSetup C I) (htr : ∀ e ∈ P ∩ I, ∃ l, e ∈ truncatedEdges C l)
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ I ∧ p.edge ∈ P) :
    weakCategoricalEquivalences (multinerveToCorr hC hE hPE hIE) :=
  weakCategoricalEquivalences.comp_mem _ _
    (weakCategoricalEquivalences_cartesianMultinerveDiagonal _ hC hE hP hI hPE hIE
      (fun _ _ _ _ _ ↦ Set.mem_univ _) htr hfac)
    corr.weakCategoricalEquivalences_ofCartesianGrid

end SSet
