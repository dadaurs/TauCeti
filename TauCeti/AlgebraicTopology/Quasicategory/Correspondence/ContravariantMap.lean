/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapComparison
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapDetection
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanEquivalence

/-!
# The contravariant embedding for the minimal geometric setup

For every quasicategory C, the canonical contravariant functor into
correspondences with invertible right legs induces a homotopy equivalence
on the entire two-sided mapping space between every pair of objects.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

open spanAnima

variable {C : SSet.{u}} [Quasicategory C] (x y : C.op _⦋0⦌)

/-- The actual morphism on two-sided mapping spaces is a weak equivalence. -/
theorem isWeakHomotopyEquivalence_mappingSpace_map_contravariant :
    IsWeakHomotopyEquivalence (mappingSpace.map x y (contravariant isGeometricSetup_core)) := by
  rw [isWeakHomotopyEquivalence_iff_homEquiv isGeometricSetup_core, homEquiv_contravariant]
  have := isWeakHomotopyEquivalence_inclusion (opObjEquiv x) (opObjEquiv y)
  infer_instance

/-- The comparison admits an inverse up to simplicial homotopies in both directions. -/
theorem exists_mappingSpace_map_contravariant_inverse :
    let p := mappingSpace.map x y (contravariant isGeometricSetup_core)
    ∃ r, Nonempty (Homotopy (p ≫ r) (𝟙 _)) ∧ Nonempty (Homotopy (r ≫ p) (𝟙 _)) := by
  have := quasicategory (isGeometricSetup_core (C := C))
  exact (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).1
    (isWeakHomotopyEquivalence_mappingSpace_map_contravariant x y)

end SSet.corr
