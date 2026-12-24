/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.Flat.Amitsur.Indexed
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.AlgComplex.Exact
import TauCeti.RingTheory.Flat.Amitsur.TensorPower
import TauCeti.RingTheory.Perfect.PiTensorProduct
import TauCeti.RingTheory.PiTensorProduct.Equiv
import TauCeti.RingTheory.Valuation.Extension

/-!
# The Amitsur complex of a v-cover is exact up to Frobenius

Let `A` be a ring in which a prime `p` vanishes, and let `A →+* B` be a v-cover. No flatness,
finiteness or perfectness is assumed. This file proves that the augmented Amitsur complex
`A → B → B ⊗[A] B → ⋯` is exact up to Frobenius: every cocycle has a `p ^ e`-th power which is a
coboundary. If `A` and `B` are perfect, it follows that the complex is exact in positive degrees.

By `TauCeti.AlgComplex.ValExact.frobExact`, exactness up to Frobenius can be checked after base
change to the valuation rings `V` over `A`. A v-cover gives a faithfully flat extension `W` of `V`
which receives a homomorphism `ψ` of `A`-algebras from `B`. Over such a `W` the complex is
contracted by `w ⊗ (b₀ ⊗ ⋯ ⊗ bₙ) ↦ w ψ(b₀) ⊗ (b₁ ⊗ ⋯ ⊗ bₙ)`, and by flatness it is exact over `V`.

The complex is written with the tensor powers of `B`, whose differential is
`TauCeti.Amitsur.tensorPowerDifferential`, since powers of cochains are taken in these rings. In
degree `-1` the corresponding statement is that the kernel of `A →+* B` is nil. It holds for every
homomorphism which is surjective on prime spectra, by
`PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical`.

## Main results

* `TauCeti.Amitsur.exists_tensorPowerDifferential_eq_pow_of_isVCover`: cocycles of positive degree
  are coboundaries up to Frobenius.
* `RingHom.IsVCover.exists_algebraMap_eq_pow_of_tmul_one_eq_one_tmul`: the same in degree zero.
* `TauCeti.Amitsur.exact_tensorPowerDifferential_of_isVCover`: exactness in positive degrees for
  perfect rings.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in the case of Witt vectors of length one.
-/

public section

universe u v w

open TensorProduct

namespace TauCeti.Amitsur

/-! ### The differentials of the augmented complex -/

section Augmented

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-- The alternating sum `B^{⊗ n} → B^{⊗ (n + 1)}` of the insertions of a unit. For `n = 0` it is the
structure map `A → B`, and for `n + 1` it is `tensorPowerDifferential B n`. -/
private noncomputable def insertDifferential (n : ℕ) :
    (⨂[A] _ : Fin n, B) →ₗ[A] ⨂[A] _ : Fin (n + 1), B :=
  ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
    (PiTensorProduct.fiberwiseMul (R := A) (A := fun _ ↦ B) j.succAbove).toLinearMap

/-- The differential is the alternating sum of the insertions of a unit. -/
private theorem insertDifferential_apply (n : ℕ) (x : ⨂[A] _ : Fin n, B) :
    insertDifferential A B n x = ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
      PiTensorProduct.fiberwiseMul (R := A) (A := fun _ ↦ B) j.succAbove x := by
  rw [insertDifferential, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ map_zsmul (LinearMap.applyₗ (R := A) x) _ _

/-- In positive degree, `insertDifferential` is the differential of the tensor powers. -/
private theorem insertDifferential_succ (n : ℕ) :
    insertDifferential A B (n + 1) = tensorPowerDifferential (R := A) B n :=
  LinearMap.ext fun x ↦ by rw [insertDifferential_apply, tensorPowerDifferential_apply]

variable {B} in
/-- The differential on pure tensors. -/
private theorem insertDifferential_tprod (n : ℕ) (b : Fin n → B) :
    insertDifferential A B n (PiTensorProduct.tprod A b) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • PiTensorProduct.tprod A (j.insertNth 1 b) := by
  rw [insertDifferential_apply]
  cases n with
  | zero =>
    have hb : Fin.cons 1 b = (1 : Fin 1 → B) := funext fun i ↦ by rw [Fin.eq_zero i]; simp
    simp [hb, PiTensorProduct.one_def]
  | succ n => simp only [PiTensorProduct.insertUnit_tprod]

variable {A B} in
/-- The value of a linear map on the differential of a pure tensor. -/
private theorem map_insertDifferential_tprod {N : Type*} [AddCommGroup N] [Module A N] {n : ℕ}
    (g : (⨂[A] _ : Fin (n + 1), B) →ₗ[A] N) (b : Fin n → B) :
    g (insertDifferential A B n (PiTensorProduct.tprod A b)) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • g (PiTensorProduct.tprod A (j.insertNth 1 b)) := by
  rw [insertDifferential_tprod, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_zsmul g _ _

/-- The composition of two successive differentials is zero. -/
private theorem insertDifferential_comp (n : ℕ) :
    insertDifferential A B (n + 1) ∘ₗ insertDifferential A B n = 0 := by
  cases n with
  | zero =>
    ext b
    simp [insertDifferential_apply, Fin.sum_univ_two]
  | succ n =>
    rw [insertDifferential_succ, insertDifferential_succ, tensorPowerDifferential_comp]

/-- The differential is an integral combination of homomorphisms of algebras. -/
private theorem insertDifferential_mem_intSpan (n : ℕ) :
    insertDifferential A B n ∈ NonUnitalAlgHom.intSpan A _ _ :=
  sum_mem fun _ _ ↦ zsmul_mem (AlgHom.toLinearMap_mem_intSpan _) _

/-! ### Contraction over an algebra which receives a map from the cover -/

variable {A B} {W : Type w} [CommRing W] [Algebra A W] (ψ : B →ₐ[A] W)

/-- The contraction `w ⊗ (b₀ ⊗ ⋯ ⊗ bₙ) ↦ w ψ(b₀) ⊗ (b₁ ⊗ ⋯ ⊗ bₙ)`. -/
private noncomputable def contract (n : ℕ) :
    W ⊗[A] (⨂[A] _ : Fin (n + 1), B) →ₗ[A] W ⊗[A] (⨂[A] _ : Fin n, B) :=
  tensorProductMulLeft (R := A) W _ ∘ₗ
    (ψ.toLinearMap.rTensor _ ∘ₗ
      (PiTensorProduct.finConsEquiv A fun _ : Fin (n + 1) ↦ B).symm.toLinearMap).lTensor W

/-- The contraction on pure tensors. -/
private theorem contract_tmul_tprod (n : ℕ) (w : W) (b : Fin (n + 1) → B) :
    contract ψ n (w ⊗ₜ PiTensorProduct.tprod A b) =
      (w * ψ (b 0)) ⊗ₜ PiTensorProduct.tprod A (Fin.tail b) := by
  simp [contract]

/-- The contraction splits the augmentation. -/
private theorem contract_comp_insertDifferential_zero :
    contract ψ 0 ∘ₗ (insertDifferential A B 0).lTensor W = LinearMap.id := by
  ext w b
  simp [insertDifferential_tprod, contract_tmul_tprod]

/-- The contraction is a homotopy between the identity and zero. -/
private theorem contract_comp_insertDifferential_succ (n : ℕ) :
    contract ψ (n + 1) ∘ₗ (insertDifferential A B (n + 1)).lTensor W =
      LinearMap.id - (insertDifferential A B n).lTensor W ∘ₗ contract ψ n := by
  ext w b
  have h₀ (j : Fin (n + 1)) : j.succ.insertNth (α := fun _ ↦ B) 1 b 0 = b 0 := by
    conv_lhs => rw [← Fin.cons_self_tail b, Fin.insertNth_succ_cons, Fin.cons_zero]
  have h := map_insertDifferential_tprod (contract ψ (n + 1) ∘ₗ TensorProduct.mk A W _ w) b
  have h' := map_insertDifferential_tprod (TensorProduct.mk A W _ (w * ψ (b 0))) (Fin.tail b)
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, contract_tmul_tprod] at h h'
  simp [-zsmul_eq_mul, h, h', contract_tmul_tprod, Fin.sum_univ_succ (n := n + 1), h₀,
    Fin.tail_insertNth_succ, pow_succ, sub_eq_add_neg]

include ψ in
/-- The augmentation is injective over an algebra which receives a map from `B`. -/
private theorem injective_lTensor_insertDifferential_zero :
    Function.Injective ((insertDifferential A B 0).lTensor W) :=
  Function.LeftInverse.injective (g := contract ψ 0)
    (DFunLike.congr_fun (contract_comp_insertDifferential_zero ψ))

include ψ in
/-- The augmented complex is exact in degrees `≥ 0` over an algebra which receives a map from
`B`. -/
private theorem exact_lTensor_insertDifferential (n : ℕ) :
    Function.Exact ((insertDifferential A B n).lTensor W)
      ((insertDifferential A B (n + 1)).lTensor W) := by
  refine LinearMap.exact_of_comp_of_mem_range ?_ fun x hx ↦ ⟨contract ψ n x, ?_⟩
  · rw [← LinearMap.lTensor_comp, insertDifferential_comp, LinearMap.lTensor_zero]
  · have h := DFunLike.congr_fun (contract_comp_insertDifferential_succ ψ n) x
    rw [LinearMap.comp_apply, hx, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm

/-! ### The augmented complex as a complex of algebras -/

variable (A B)

/-- The terms `0, A, B, B ⊗ B, …` of the augmented Amitsur complex, where `A` is the tensor power
with no factors. -/
private abbrev AugmentedTerm : ℕ → Type (max u v)
  | 0 => PUnit
  | n + 1 => ⨂[A] _ : Fin n, B

private noncomputable instance : ∀ n, CommRing (AugmentedTerm A B n)
  | 0 => inferInstanceAs (CommRing PUnit)
  | n + 1 => inferInstanceAs (CommRing (⨂[A] _ : Fin n, B))

private noncomputable instance : ∀ n, Algebra A (AugmentedTerm A B n)
  | 0 => inferInstanceAs (Algebra A PUnit)
  | n + 1 => inferInstanceAs (Algebra A (⨂[A] _ : Fin n, B))

/-- The augmented Amitsur complex `0 → A → B → B ⊗ B → ⋯`. -/
private noncomputable def augmentedComplex : AlgComplex A where
  K := AugmentedTerm A B
  d
    | 0 => 0
    | n + 1 => insertDifferential A B n
  d_mem
    | 0 => zero_mem _
    | n + 1 => insertDifferential_mem_intSpan A B n
  d_d
    | 0, _ => map_zero (insertDifferential A B 0)
    | n + 1, x => DFunLike.congr_fun (insertDifferential_comp A B n) x

variable {A B}

include ψ in
/-- The complex `0 → A → B → ⋯` is exact over an algebra which receives a map from `B`. -/
private theorem exact_baseChange_augmentedComplex (n : ℕ) :
    Function.Exact (((augmentedComplex A B).baseChange W).d n)
      (((augmentedComplex A B).baseChange W).d (n + 1)) := by
  cases n with
  | zero =>
    refine LinearMap.exact_of_comp_of_mem_range (AlgComplex.d_comp_d _ 0) fun x hx ↦ ?_
    rw [injective_lTensor_insertDifferential_zero ψ (hx.trans (map_zero _).symm)]
    exact zero_mem _
  | succ n => exact exact_lTensor_insertDifferential ψ n

end Augmented

/-! ### Exactness for v-covers -/

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The augmented Amitsur complex of a v-cover is exact up to Frobenius. -/
private theorem frobExact_augmentedComplex (p : ℕ) [Fact p.Prime]
    (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) : (augmentedComplex A B).FrobExact p := by
  refine AlgComplex.ValExact.frobExact (AlgComplex.valExact_iff.mpr fun V _ _ _ _ ↦
    .of_exact fun n ↦ ?_) hA (inferInstanceAs (Subsingleton PUnit))
  obtain ⟨W, _, _, _, e, ψ, he, _, hψ⟩ := (RingHom.isVCover_iff _).mp h V (algebraMap A V)
  let _ : Algebra V W := e.toAlgebra
  let _ : Algebra A W := (e.comp (algebraMap A V)).toAlgebra
  have : IsScalarTower A V W := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.FaithfullyFlat V W :=
    RingHom.faithfullyFlat_algebraMap_iff.mp (.of_injective_of_isLocalHom he)
  let ψ' : B →ₐ[A] W := { ψ with commutes' := RingHom.congr_fun hψ }
  exact AlgComplex.exact_baseChange_of_faithfullyFlat V W (exact_baseChange_augmentedComplex ψ' n)

/-- For a v-cover, every cocycle of the augmented complex which has positive degree becomes a
coboundary after raising it to a `p ^ e`-th power. -/
private theorem exists_insertDifferential_eq_pow (p : ℕ) [Fact p.Prime]
    (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) {n : ℕ} {z : ⨂[A] _ : Fin (n + 1), B}
    (hz : insertDifferential A B (n + 1) z = 0) :
    ∃ (e : ℕ) (y : ⨂[A] _ : Fin n, B), insertDifferential A B n y = z ^ p ^ e :=
  AlgComplex.frobExact_iff.mp (frobExact_augmentedComplex p h hA) (n + 1) z hz

/-- **Amitsur cocycles of a v-cover are coboundaries up to Frobenius.** Let `p` be a prime which
vanishes in `A` and let `A →+* B` be a v-cover. Then every cocycle in positive degree of the complex
of the tensor powers of `B` over `A` has a `p ^ e`-th power which is a coboundary. -/
theorem exists_tensorPowerDifferential_eq_pow_of_isVCover (p : ℕ) [Fact p.Prime]
    (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) {n : ℕ} {z : ⨂[A] _ : Fin (n + 2), B}
    (hz : tensorPowerDifferential (R := A) B (n + 1) z = 0) :
    ∃ (e : ℕ) (y : ⨂[A] _ : Fin (n + 1), B),
      tensorPowerDifferential (R := A) B n y = z ^ p ^ e := by
  rw [← insertDifferential_succ] at hz ⊢
  exact exists_insertDifferential_eq_pow p h hA hz

/-- The complex of the tensor powers of `B` over `A` is exact in positive degrees, if `A →+* B` is a
v-cover of perfect rings in which `p = 0`. -/
theorem exact_tensorPowerDifferential_of_isVCover (p : ℕ) [Fact p.Prime] [PerfectRing A p]
    [PerfectRing B p] (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) (n : ℕ) :
    Function.Exact (tensorPowerDifferential (R := A) B n)
      (tensorPowerDifferential (R := A) B (n + 1)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have := Module.subsingleton A (⨂[A] _ : Fin (n + 1), B)
    have := Module.subsingleton A (⨂[A] _ : Fin (n + 2), B)
    exact fun z ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ by
      rw [Subsingleton.elim z 0, map_zero]⟩
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hA
  have : ExpChar A p := .prime Fact.out
  have hK (n : ℕ) : PerfectRing ((augmentedComplex A B).K (n + 1)) p :=
    inferInstanceAs (PerfectRing (⨂[A] _ : Fin n, B) p)
  rw [← insertDifferential_succ, ← insertDifferential_succ]
  exact (frobExact_augmentedComplex p h hA).exact hA (n + 2)

/-- Let `p` be a prime which vanishes in `A` and let `A →+* B` be a v-cover. If `b : B` satisfies
`b ⊗ 1 = 1 ⊗ b` in `B ⊗[A] B`, then some power `b ^ p ^ e` comes from `A`.

The condition `p = 0` cannot be dropped. Let `k` be a field of characteristic zero, let
`A = k[x, y] / (x y (x - y))` be the coordinate ring of three lines in the plane, and let
`B = k[x, y] / (y) × k[x, y] / (x) × k[x, y] / (x - y)` be the product of the coordinate rings of
the lines. The elements `b` of `B` with `b ⊗ 1 = 1 ⊗ b` are those with a common value at the origin.
For `b = (1 + x, 1, 1)` and `n > 0` the power `b ^ n` does not come from `A`: a polynomial which is
`1` on the lines `x = 0` and `x = y` has linear part zero, but the linear part of `(1 + x) ^ n` on
the line `y = 0` is `n x`. -/
theorem _root_.RingHom.IsVCover.exists_algebraMap_eq_pow_of_tmul_one_eq_one_tmul
    (p : ℕ) [Fact p.Prime] (h : (algebraMap A B).IsVCover) (hA : (p : A) = 0) {b : B}
    (hb : b ⊗ₜ[A] (1 : B) = 1 ⊗ₜ b) : ∃ (e : ℕ) (a : A), algebraMap A B a = b ^ p ^ e := by
  -- `ι n i` is the inclusion of the factor `i` into the tensor power with `n` factors.
  let ι (n : ℕ) (i : Fin n) : B →ₐ[A] ⨂[A] _ : Fin n, B :=
    PiTensorProduct.singleAlgHom (A := fun _ ↦ B) i
  have hι : ι 2 1 b = ι 2 0 b := by
    simpa using congrArg (Algebra.TensorProduct.productMap (ι 2 0) (ι 2 1)) hb.symm
  have hz : insertDifferential A B 1 (ι 1 0 b) = 0 := by
    have h (j : Fin 2) : PiTensorProduct.fiberwiseMul (R := A) (A := fun _ ↦ B) j.succAbove
        (ι 1 0 b) = ι 2 (j.succAbove 0) b :=
      PiTensorProduct.fiberwiseMul_singleAlgHom (A := fun _ ↦ B) _ _ _
    simp [insertDifferential_apply, Fin.sum_univ_two, h, hι]
  obtain ⟨e, y, hy⟩ := exists_insertDifferential_eq_pow p h hA hz
  -- The cochains of degree `-1` are the elements of `A`.
  obtain ⟨a, rfl⟩ : ∃ a, algebraMap A (⨂[A] _ : Fin 0, B) a = y :=
    ⟨PiTensorProduct.isEmptyAlgEquiv (Fin 0) (fun _ ↦ B) y, by
      rw [Algebra.algebraMap_eq_smul_one, ← PiTensorProduct.isEmptyAlgEquiv_symm_apply,
        AlgEquiv.symm_apply_apply]⟩
  refine ⟨e, a, ?_⟩
  rw [insertDifferential_apply] at hy
  simpa [ι, -PiTensorProduct.singleAlgHom_apply] using
    congrArg (PiTensorProduct.subsingletonAlgEquiv 0 fun _ : Fin 1 ↦ B) hy

end TauCeti.Amitsur
