/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Split distinguished triangles

A splitting of a short complex identifies its middle object with a biproduct. With zero
connecting morphism the resulting triangle is distinguished.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

/-- A split short complex gives a distinguished triangle with zero connecting map. -/
theorem CategoryTheory.ShortComplex.Splitting.distinguished {D : Type*} [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {S : ShortComplex D} (s : S.Splitting) :
    Triangle.mk S.f S.g 0 ∈ distTriang D := by
  refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished S.X₁ S.X₃) _
    (Triangle.isoMk _ _ (Iso.refl _) s.isoBinaryBiproduct (Iso.refl _) ?_ ?_ ?_)
  · apply biprod.hom_ext <;> simp
  · simp
  · simp
