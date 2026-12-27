/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Comparison
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Integer-indexed continuous cochains

Extend continuous inhomogeneous cochains by zero below degree zero. The
resulting complex has the usual differential in nonnegative degrees, and
over a locally compact group its cohomology identifies with the underlying
modules of continuous cohomology.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Limits ComplexShape HomologicalComplex

universe u v w

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep.{max v w} k G)
  (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)

/-- The integer-indexed complex of continuous inhomogeneous cochains. -/
abbrev continuousCochainsInt : CochainComplex (ModuleCat.{max v w} k) ℤ :=
  (continuousInhomogeneousCochains X hX).extend embeddingUpNat

theorem isZero_continuousCochainsInt_X {i : ℤ} (hi : i < 0) :
    IsZero ((continuousCochainsInt X hX).X i) :=
  isZero_extend_X _ _ i fun n ↦ ne_of_gt (hi.trans_le (Int.natCast_nonneg n))

theorem isZero_continuousCochainsInt_homology {i : ℤ} (hi : i < 0) :
    IsZero ((continuousCochainsInt X hX).homology i) :=
  (exactAt_iff_isZero_homology _ _).mp
    (extend_exactAt _ embeddingUpNat i fun n ↦ ne_of_gt (hi.trans_le (Int.natCast_nonneg n)))

/-- Cochains in a nonnegative degree are continuous functions on tuples. -/
@[expose] def continuousCochainsIntXIso (n : ℕ) :
    (continuousCochainsInt X hX).X n ≅ ModuleCat.of k C(Fin n → G, X.V) :=
  (continuousInhomogeneousCochains X hX).extendXIso embeddingUpNat (i := n) rfl

theorem continuousCochainsInt_d (n : ℕ) :
    (continuousCochainsInt X hX).d n (↑(n + 1 : ℕ)) =
      (continuousCochainsIntXIso X hX n).hom ≫
        ModuleCat.ofHom (continuousInhomogeneousCochainsD X hX n) ≫
        (continuousCochainsIntXIso X hX (n + 1)).inv := by
  refine (extend_d_eq (continuousInhomogeneousCochains X hX) embeddingUpNat
    (i := n) (j := n + 1) rfl rfl).trans ?_
  simp only [continuousCochainsIntXIso, CochainComplex.of_d]

/-- Over a locally compact group the homology agrees with Mathlib's continuous cohomology. -/
@[expose] def continuousCochainsIntHomologyIso [LocallyCompactSpace G] (n : ℕ) :
    (continuousCochainsInt X hX).homology n ≅
      (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n X) :=
  (continuousInhomogeneousCochains X hX).extendHomologyIso embeddingUpNat (j := n) rfl ≪≫
    continuousInhomogeneousCochainsHomologyIso X hX n

end TopRep
