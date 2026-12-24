/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.CosimplicialObject.Basic
public import TauCeti.Algebra.Category.CommAlgCat.TruncatedWittVector
public import TauCeti.Algebra.Category.CommAlgCat.WittVector

import TauCeti.RingTheory.WittVector.Exact

/-!
# Witt vectors of an exact cosimplicial algebra

Let `X` be a cosimplicial commutative `R`-algebra whose augmented complex `R → X 0 → X 1 → ⋯`, with
the alternating sums of the cofaces as differentials, is exact in some degree. This file proves that
the augmented complexes of the cosimplicial algebras `n ↦ W_m(X n)` and `n ↦ W(X n)` are exact in
the same degree. The Witt vectors are applied to the cofaces and not to their alternating sums. No
condition on the characteristic of `R` or on the Frobenius of `X n` is needed.

Exactness of the complexes with terms `W_m(X n) ⊗ M` and `W(X n) ⊗ M`, for `M` flat over `W_m(R)` or
over `W(R)`, follows by `CommAlgCat.exact_mk_one_tensorComplex` and
`CommAlgCat.exactAt_succ_tensorComplex`.

## Main results

* `CommAlgCat.exact_algebraMap_cofaceDifferential_truncatedWittVector` and
  `CommAlgCat.exact_cofaceDifferential_truncatedWittVector`: exactness in degree zero and in
  positive degrees for truncated Witt vectors.
* `CommAlgCat.exact_algebraMap_cofaceDifferential_wittVector` and
  `CommAlgCat.exact_cofaceDifferential_wittVector`: the same for Witt vectors.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u w

namespace CommAlgCat

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  (X : CosimplicialObject (CommAlgCat.{w} R))

/-- To prove that the augmented complex of a cosimplicial algebra `Y` is exact in degree zero, one
may replace the two maps by equal functions `a` and `d` and use that `d ∘ a = 0`. -/
private theorem exact_algebraMap_cofaceDifferential_of_eq
    {Y : CosimplicialObject (CommAlgCat.{w} R)} {a : R → Y.obj ⦋0⦌} {d : Y.obj ⦋0⦌ → Y.obj ⦋1⦌}
    (ha : ⇑(algebraMap R (Y.obj ⦋0⦌)) = a) (hd : ⇑(cofaceDifferential Y 0) = d)
    (h : (∀ x, d (a x) = 0) → Function.Exact a d) :
    Function.Exact (algebraMap R (Y.obj ⦋0⦌)) (cofaceDifferential Y 0) := by
  subst ha hd
  exact h (cofaceDifferential_zero_algebraMap Y)

/-- To prove that the complex of a cosimplicial algebra `Y` is exact in degree `n + 1`, one may
replace the two differentials by equal functions `d` and `d'` and use that `d' ∘ d = 0`. -/
private theorem exact_cofaceDifferential_of_eq {Y : CosimplicialObject (CommAlgCat.{w} R)} {n : ℕ}
    {d : Y.obj ⦋n⦌ → Y.obj ⦋n + 1⦌} {d' : Y.obj ⦋n + 1⦌ → Y.obj ⦋n + 1 + 1⦌}
    (hd : ⇑(cofaceDifferential Y n) = d) (hd' : ⇑(cofaceDifferential Y (n + 1)) = d')
    (h : (∀ x, d' (d x) = 0) → Function.Exact d d') :
    Function.Exact (cofaceDifferential Y n) (cofaceDifferential Y (n + 1)) := by
  subst hd hd'
  exact h (cofaceDifferential_cofaceDifferential Y n)

section Truncated

/-- The differential of the cosimplicial algebra `n ↦ W_m(X n)` is the alternating sum of the maps
induced by the cofaces of `X`. -/
theorem cofaceDifferential_truncatedWittVector_apply (m n : ℕ)
    (x : TruncatedWittVector p m (X.obj ⦋n⦌)) :
    cofaceDifferential (X ⋙ truncatedWittVector p m R) n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      TruncatedWittVector.map m ((X.δ i).hom : X.obj ⦋n⦌ →+* X.obj ⦋n + 1⦌) x :=
  cofaceDifferential_apply (X ⋙ truncatedWittVector p m R) n x

variable {X}

/-- If the image of `R → X 0` is the kernel of `X 0 → X 1`, then the image of `W_m(R) → W_m(X 0)`
is the kernel of `W_m(X 0) → W_m(X 1)`. -/
theorem exact_algebraMap_cofaceDifferential_truncatedWittVector (m : ℕ)
    (h : Function.Exact (algebraMap R (X.obj ⦋0⦌)) (cofaceDifferential X 0)) :
    Function.Exact
      (algebraMap (TruncatedWittVector p m R) ((X ⋙ truncatedWittVector p m R).obj ⦋0⦌))
      (cofaceDifferential (X ⋙ truncatedWittVector p m R) 0) := by
  rw [funext (cofaceDifferential_apply X 0)] at h
  exact exact_algebraMap_cofaceDifferential_of_eq
    (funext (algebraMap_truncatedWittVector_obj p m _))
    (funext (cofaceDifferential_truncatedWittVector_apply X m 0))
    (TruncatedWittVector.exact_map_sum_zsmul_map h m)

/-- If the complex of the cosimplicial algebra `X` is exact in degree `n + 1`, then so is the
complex of `W_m(X)`. -/
theorem exact_cofaceDifferential_truncatedWittVector (m : ℕ) {n : ℕ}
    (h : Function.Exact (cofaceDifferential X n) (cofaceDifferential X (n + 1))) :
    Function.Exact (cofaceDifferential (X ⋙ truncatedWittVector p m R) n)
      (cofaceDifferential (X ⋙ truncatedWittVector p m R) (n + 1)) := by
  rw [funext (cofaceDifferential_apply X n), funext (cofaceDifferential_apply X (n + 1))] at h
  exact exact_cofaceDifferential_of_eq
    (funext (cofaceDifferential_truncatedWittVector_apply X m n))
    (funext (cofaceDifferential_truncatedWittVector_apply X m (n + 1)))
    (TruncatedWittVector.exact_sum_zsmul_map h m)

end Truncated

section Full

/-- The differential of the cosimplicial algebra `n ↦ W(X n)` is the alternating sum of the maps
induced by the cofaces of `X`. -/
theorem cofaceDifferential_wittVector_apply (n : ℕ)
    (x : WittVector p (X.obj ⦋n⦌)) :
    cofaceDifferential (X ⋙ wittVector p R) n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      WittVector.map ((X.δ i).hom : X.obj ⦋n⦌ →+* X.obj ⦋n + 1⦌) x :=
  (cofaceDifferential_apply (X ⋙ wittVector p R) n x).trans <| Finset.sum_congr rfl fun i _ ↦
    congrArg _ (wittVector_map_hom_apply p (X.δ i) x)

variable {X}

/-- If the image of `R → X 0` is the kernel of `X 0 → X 1`, then the image of `W(R) → W(X 0)`
is the kernel of `W(X 0) → W(X 1)`. -/
theorem exact_algebraMap_cofaceDifferential_wittVector
    (h : Function.Exact (algebraMap R (X.obj ⦋0⦌)) (cofaceDifferential X 0)) :
    Function.Exact
      (algebraMap (WittVector p R) ((X ⋙ wittVector p R).obj ⦋0⦌))
      (cofaceDifferential (X ⋙ wittVector p R) 0) := by
  rw [funext (cofaceDifferential_apply X 0)] at h
  exact exact_algebraMap_cofaceDifferential_of_eq (funext (algebraMap_wittVector_obj p _))
    (funext (cofaceDifferential_wittVector_apply X 0)) (WittVector.exact_map_sum_zsmul_map h)

/-- If the complex of the cosimplicial algebra `X` is exact in degree `n + 1`, then so is the
complex of `W(X)`. -/
theorem exact_cofaceDifferential_wittVector {n : ℕ}
    (h : Function.Exact (cofaceDifferential X n) (cofaceDifferential X (n + 1))) :
    Function.Exact (cofaceDifferential (X ⋙ wittVector p R) n)
      (cofaceDifferential (X ⋙ wittVector p R) (n + 1)) := by
  rw [funext (cofaceDifferential_apply X n), funext (cofaceDifferential_apply X (n + 1))] at h
  exact exact_cofaceDifferential_of_eq (funext (cofaceDifferential_wittVector_apply X n))
    (funext (cofaceDifferential_wittVector_apply X (n + 1))) (WittVector.exact_sum_zsmul_map h)

end Full

end CommAlgCat
