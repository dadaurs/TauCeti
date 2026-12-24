/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import TauCeti.CategoryTheory.Triangulated.HomExact

/-!
# Naturality of connecting morphisms of distinguished triangles

Let `T` and `T'` be distinguished triangles, and let `a : T.obj₁ ⟶ T'.obj₁`, `b : T.obj₂ ⟶ T'.obj₂`
and `c : T.obj₃ ⟶ T'.obj₃` be morphisms compatible with the first two morphisms of the triangles.
In general `a`, `b` and `c` need not be compatible with the connecting morphisms: only some
morphism `T.obj₃ ⟶ T'.obj₃` is. If every morphism `T.obj₁⟦1⟧ ⟶ T'.obj₃` vanishes, there is only
one morphism `c` making the middle square commute, so that `(a, b, c)` is a morphism of triangles
(`CategoryTheory.Pretriangulated.Triangle.comm₃_of_comm₁_of_comm₂`).

This makes connecting morphisms natural for triangles whose first object is `≤ n` and whose third
object is `≥ n` for a t-structure.

## References

* A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  Proposition 1.1.9.
-/

public section

namespace CategoryTheory.Pretriangulated

open Limits

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  {T T' : Triangle C}

/-- If every morphism `T.obj₁⟦1⟧ ⟶ T'.obj₃` between distinguished triangles vanishes, then
morphisms between their vertices which are compatible with the first two morphisms of the
triangles are compatible with the connecting morphisms. -/
theorem Triangle.comm₃_of_comm₁_of_comm₂ (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
    (h : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ T'.obj₃, g = 0)
    {a : T.obj₁ ⟶ T'.obj₁} {b : T.obj₂ ⟶ T'.obj₂} {c : T.obj₃ ⟶ T'.obj₃}
    (comm₁ : T.mor₁ ≫ b = a ≫ T'.mor₁) (comm₂ : T.mor₂ ≫ c = b ≫ T'.mor₂) :
    T.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T'.mor₃ := by
  obtain ⟨c', comm₂', comm₃⟩ := complete_distinguished_triangle_morphism T T' hT hT' a b comm₁
  obtain rfl : c' = c := T.mor₂_comp_injective hT h (comm₂'.trans comm₂.symm)
  exact comm₃

end CategoryTheory.Pretriangulated
