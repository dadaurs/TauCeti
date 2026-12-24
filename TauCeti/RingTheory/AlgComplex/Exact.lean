/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.AlgComplex.FrobeniusExact

/-!
# Exactness and exactness up to Frobenius

Let `L` be a complex `K 0 → K 1 → ⋯` of algebras as in `TauCeti.AlgComplex`, and let `p` be a prime
which vanishes in the base ring. If `L` is exact in positive degrees, then it is exact up to
Frobenius. If the terms of `L` are perfect, then the converse holds: a primitive of `z ^ p ^ e` has
a unique `p ^ e`-th root, which is a primitive of `z`. Ordinary exactness descends along faithfully
flat extensions of the base ring, one degree at a time.

## Main results

* `TauCeti.AlgComplex.FrobExact.of_exact`: exactness implies exactness up to Frobenius.
* `TauCeti.AlgComplex.FrobExact.exact`: for perfect terms, exactness up to Frobenius implies
  exactness.
* `TauCeti.AlgComplex.exact_baseChange_of_faithfullyFlat`: exactness over a faithfully flat
  extension `W` of `V` implies exactness over `V`.
-/

public section

open TensorProduct

namespace TauCeti.AlgComplex

variable {A : Type*} [CommRing A] {L : AlgComplex A} {p : ℕ}

/-- A complex of algebras which is exact in positive degrees is exact up to Frobenius. -/
theorem FrobExact.of_exact (h : ∀ n, Function.Exact (L.d n) (L.d (n + 1))) : L.FrobExact p :=
  frobExact_iff.mpr fun n z hz ↦ ⟨0, by simpa using (h n z).mp hz⟩

/-- A complex of algebras over a ring in which `p = 0` is exact at a perfect term if it is exact up
to Frobenius and the preceding term is perfect. -/
theorem FrobExact.exact [Fact p.Prime] (h : L.FrobExact p) (hp : (p : A) = 0) (n : ℕ)
    [PerfectRing (L.K n) p] [PerfectRing (L.K (n + 1)) p] :
    Function.Exact (L.d n) (L.d (n + 1)) :=
  LinearMap.exact_of_comp_of_mem_range (L.d_comp_d n) fun z hz ↦ by
    obtain ⟨e, y, hy⟩ := frobExact_iff.mp h n z hz
    obtain ⟨y, rfl⟩ := (PerfectRing.bijective_frobenius (p := p ^ e)).surjective y
    exact ⟨y, (PerfectRing.bijective_frobenius (p := p ^ e)).injective <|
      (L.d_pow hp n e y).symm.trans hy⟩

/-- Let `V → W` be a faithfully flat homomorphism of `A`-algebras. If `W ⊗[A] L` is exact in some
positive degree, then so is `V ⊗[A] L`. -/
theorem exact_baseChange_of_faithfullyFlat (V W : Type*) [CommRing V] [CommRing W] [Algebra A V]
    [Algebra A W] [Algebra V W] [IsScalarTower A V W] [Module.FaithfullyFlat V W] {n : ℕ}
    (h : Function.Exact ((L.baseChange W).d n) ((L.baseChange W).d (n + 1))) :
    Function.Exact ((L.baseChange V).d n) ((L.baseChange V).d (n + 1)) := by
  apply Module.FaithfullyFlat.lTensor_reflects_exact V W
  let e (n : ℕ) := AlgebraTensorModule.cancelBaseChange A V V W (L.K n)
  have he (n : ℕ) : (e (n + 1)).toLinearMap ∘ₗ ((L.baseChange V).d n).lTensor W =
      ((L.baseChange W).d n).restrictScalars V ∘ₗ (e n).toLinearMap := by
    refine TensorProduct.ext' fun w (x : V ⊗[A] L.K n) ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul v x => simp [e]
    | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  exact (Function.Exact.iff_of_ladder_linearEquiv (he n).symm (he (n + 1)).symm).mp h

end TauCeti.AlgComplex
