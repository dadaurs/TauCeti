/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

import all TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Iterated tensor powers

The isomorphism `TauCeti.tensorPowMulIso X m n : (X^{⊗m})^{⊗n} ≅ X^{⊗(m * n)}` is defined by
recursion on `n`. This file states the recursion: the isomorphism is the identity for `n = 0`, and
for `n + 1` it applies the isomorphism for `n` to the last `n` factors `X^{⊗m}` and joins the
result to the first one by `TauCeti.tensorPowAddIso`.

## Main results

* `TauCeti.tensorPowMulIso_zero`, `TauCeti.tensorPowMulIso_succ`: the recursion for
  `TauCeti.tensorPowMulIso`, and `TauCeti.tensorPowMulIso_succ_hom` for its morphism.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The zeroth tensor power of `X^{⊗m}` is identified with the unit by the identity. -/
@[simp]
theorem tensorPowMulIso_zero (X : C) (m : ℕ) :
    tensorPowMulIso X m 0 = Iso.refl (tensorPow (tensorPow X m) 0) :=
  (rfl)

/-- Recursive step of `tensorPowMulIso`. -/
theorem tensorPowMulIso_succ (X : C) (m n : ℕ) :
    tensorPowMulIso X m (n + 1) =
      whiskerLeftIso (tensorPow X m) (tensorPowMulIso X m n) ≪≫ tensorPowAddIso X m (m * n) ≪≫
        eqToIso (congrArg (tensorPow X) (Nat.mul_succ m n).symm) :=
  (rfl)

/-- Recursive step of `tensorPowMulIso`, on forward morphisms. -/
theorem tensorPowMulIso_succ_hom (X : C) (m n : ℕ) :
    (tensorPowMulIso X m (n + 1)).hom =
      tensorPow X m ◁ (tensorPowMulIso X m n).hom ≫ (tensorPowAddIso X m (m * n)).hom ≫
        eqToHom (congrArg (tensorPow X) (Nat.mul_succ m n).symm) :=
  (rfl)

end TauCeti
