/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Valuation.ValuationRing

import TauCeti.Algebra.Polynomial.Laurent.Splitting
import TauCeti.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.TensorProduct.NilKernel

/-!
# The affine charts of the zero locus of a linear form on the projective line

Let `f` and `g` be elements of a commutative ring `R`. The closed subscheme `g X = f Y` of the
projective line over `R` is covered by the spectra of the two algebras

* `S₁ = R[x] ⧸ (g x - f)`, where `x = X / Y`,
* `S₂ = R[y] ⧸ (f y - g)`, where `y = Y / X`,

which meet in the spectrum of `R[T;T⁻¹] ⧸ (g T - f)`, with `x = T` and `y = T⁻¹`. This file proves
that the sequence

`R → S₁ × S₂ → R[T;T⁻¹] ⧸ (g T - f) → 0`

is exact, where the second map is the difference, and that it stays exact after tensoring with a
module over a ring `A` of which `R` is an algebra. The first map need not be injective, but its
kernel is nil, also after tensoring with an `A`-algebra, since the spectra of `S₁` and `S₂` cover
that of `R`: every homomorphism from `R` to a field extends to `S₁` or to `S₂`.

There is no hypothesis on `f` and `g`. The sequence is exact because the subscheme is defined by the
single linear equation `g X = f Y`: every multiple of `g T - f` in `R[T;T⁻¹]` is the sum of a
multiple by a polynomial in `T` and a multiple by a polynomial in `T⁻¹`. In general the subscheme is
larger than the blowup of the ideal `(f, g)`.

## Main definitions

* `TauCeti.LinearFormCharts.Overlap f g`: the algebra `R[T;T⁻¹] ⧸ (g T - f)`.
* `TauCeti.LinearFormCharts.leftToOverlap f g`, `TauCeti.LinearFormCharts.rightToOverlap f g`: the
  homomorphisms from `S₁` and `S₂`.

## Main results

* `TauCeti.LinearFormCharts.exists_sub_eq`,
  `TauCeti.LinearFormCharts.leftToOverlap_eq_rightToOverlap_iff`: the sequence is exact.
* `TauCeti.LinearFormCharts.exists_rTensor_sub_eq`,
  `TauCeti.LinearFormCharts.rTensor_leftToOverlap_eq_rTensor_rightToOverlap_iff`: it is exact after
  tensoring with a module.
* `TauCeti.LinearFormCharts.nonempty_algHom_or_nonempty_algHom`: every homomorphism from `R` to a
  valuation ring or a field extends to one of the charts.
* `TauCeti.LinearFormCharts.range_comap_union_range_comap`: the spectra of the charts cover that of
  `R`.
* `TauCeti.LinearFormCharts.isNilpotent_of_map_eq_zero`: an element of `R ⊗[A] B` which vanishes on
  both charts is nilpotent.
-/

public section

open Polynomial PrimeSpectrum TensorProduct
open scoped LaurentPolynomial

namespace TauCeti.LinearFormCharts

variable {R : Type*} [CommRing R] (f g : R)

/-- The coordinate ring `R[T;T⁻¹] ⧸ (g T - f)` of the intersection of the two affine charts of the
closed subscheme `g X = f Y` of the projective line over `R`. -/
abbrev Overlap : Type _ := R[T;T⁻¹] ⧸ Ideal.span {(.C g * .T 1 - .C f : R[T;T⁻¹])}

/-- The class in `Overlap f g` of a Laurent polynomial. -/
private noncomputable abbrev mk : R[T;T⁻¹] →ₐ[R] Overlap f g := Ideal.Quotient.mkₐ R _

/-- The relation `g T = f` on the overlap. -/
private theorem algebraMap_mul_mk_T :
    algebraMap R (Overlap f g) g * mk f g (.T 1) = algebraMap R _ f := by
  have h : mk f g (.C g * .T 1 - .C f) = 0 := Ideal.Quotient.mk_singleton_self _
  simpa only [map_sub, map_mul, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes,
    sub_eq_zero] using h

/-- The relation `f T⁻¹ = g` on the overlap. -/
private theorem algebraMap_mul_mk_T_neg_one :
    algebraMap R (Overlap f g) f * mk f g (.T (-1)) = algebraMap R _ g := by
  rw [← algebraMap_mul_mk_T, mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, map_one, mul_one]

/-- The restriction `x ↦ T` from the chart `R[x] ⧸ (g x - f)` to the overlap. -/
noncomputable def leftToOverlap : AdjoinRoot (C g * X - C f) →ₐ[R] Overlap f g :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (mk f g (.T 1)) (by
    simpa [sub_eq_zero] using algebraMap_mul_mk_T f g)

/-- The restriction `y ↦ T⁻¹` from the chart `R[y] ⧸ (f y - g)` to the overlap. -/
noncomputable def rightToOverlap : AdjoinRoot (C f * X - C g) →ₐ[R] Overlap f g :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (mk f g (.T (-1))) (by
    simpa [sub_eq_zero] using algebraMap_mul_mk_T_neg_one f g)

/-- The restriction from the first chart sends the class of `P(x)` to the class of `P(T)`. -/
@[simp]
theorem leftToOverlap_mk (P : R[X]) :
    leftToOverlap f g (AdjoinRoot.mk _ P) = Ideal.Quotient.mk _ (toLaurent P) := by
  have h : (leftToOverlap f g).comp (AdjoinRoot.mkₐ _) = (mk f g).comp toLaurentAlg :=
    Polynomial.algHom_ext (by simp [leftToOverlap])
  exact DFunLike.congr_fun h P

/-- The restriction from the first chart sends the coordinate `x` to the class of `T`. -/
@[simp]
theorem leftToOverlap_root :
    leftToOverlap f g (AdjoinRoot.root _) = Ideal.Quotient.mk _ (.T 1) := by
  rw [← AdjoinRoot.mk_X, leftToOverlap_mk, toLaurent_X]

/-- The restriction from the second chart sends the class of `P(y)` to the class of `P(T⁻¹)`. -/
@[simp]
theorem rightToOverlap_mk (P : R[X]) : rightToOverlap f g (AdjoinRoot.mk _ P) =
    Ideal.Quotient.mk _ (LaurentPolynomial.invert (toLaurent P)) := by
  have h : (rightToOverlap f g).comp (AdjoinRoot.mkₐ _) =
      (mk f g).comp (LaurentPolynomial.invert.toAlgHom.comp toLaurentAlg) :=
    Polynomial.algHom_ext (by simp [rightToOverlap])
  exact DFunLike.congr_fun h P

/-- The restriction from the second chart sends the coordinate `y` to the class of `T⁻¹`. -/
@[simp]
theorem rightToOverlap_root :
    rightToOverlap f g (AdjoinRoot.root _) = Ideal.Quotient.mk _ (.T (-1)) := by
  rw [← AdjoinRoot.mk_X, rightToOverlap_mk, toLaurent_X, LaurentPolynomial.invert_T]

/-! ### Exactness -/

variable {f g} in
/-- Every element of the overlap is a difference of restrictions from the two charts. -/
theorem exists_sub_eq (w : Overlap f g) :
    ∃ s t, leftToOverlap f g s - rightToOverlap f g t = w := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨P, Q, rfl⟩ := LaurentPolynomial.exists_eq_toLaurent_add_T_mul_invert_toLaurent w
  exact ⟨AdjoinRoot.mk _ P, AdjoinRoot.mk _ (-(X * Q)), by
    rw [leftToOverlap_mk, rightToOverlap_mk, ← map_sub]; simp⟩

variable {f g} in
/-- Elements of the two charts have the same restriction to the overlap if and only if they come
from one element of `R`. -/
theorem leftToOverlap_eq_rightToOverlap_iff {s : AdjoinRoot (C g * X - C f)}
    {t : AdjoinRoot (C f * X - C g)} :
    leftToOverlap f g s = rightToOverlap f g t ↔
      ∃ r : R, algebraMap R _ r = s ∧ algebraMap R _ r = t := by
  refine ⟨fun h ↦ ?_, by rintro ⟨r, rfl, rfl⟩; simp only [AlgHom.commutes]⟩
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective s
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective t
  rw [leftToOverlap_mk, rightToOverlap_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨w, hw⟩ := h
  obtain ⟨U, V, rfl⟩ := LaurentPolynomial.exists_eq_toLaurent_add_T_mul_invert_toLaurent w
  have hT : (.T (-1) * .T 1 : R[T;T⁻¹]) = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  -- Move the multiple of the relation in `T` to the left, that in `T⁻¹` to the right.
  have h : toLaurent (P - U * (C g * X - C f)) =
      LaurentPolynomial.invert (toLaurent (Q - V * (C f * X - C g))) := by
    simp only [map_sub, map_mul, toLaurent_C, toLaurent_X, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T] at hw ⊢
    linear_combination -hw + LaurentPolynomial.C g * LaurentPolynomial.invert (toLaurent V) * hT
  obtain ⟨r, hr, hr'⟩ := LaurentPolynomial.toLaurent_eq_invert_toLaurent_iff.mp h
  refine ⟨r, ?_, ?_⟩
  · rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← hr]; simp
  · rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← hr']; simp

/-! ### Tensor products -/

/-- The sum of the restrictions from the two charts is surjective, as a map of `A`-modules. -/
private theorem surjective_coprod (A : Type*) [CommSemiring A] [Algebra A R] : Function.Surjective
    (((leftToOverlap f g).restrictScalars A).toLinearMap.coprod
      ((rightToOverlap f g).restrictScalars A).toLinearMap) := fun w ↦ by
  obtain ⟨s, t, h⟩ := exists_sub_eq w
  exact ⟨(s, -t), by simpa [← sub_eq_add_neg] using h⟩

variable {f g} in
/-- Every element of the overlap tensored with `M` is a difference of restrictions from the two
charts tensored with `M`. -/
theorem exists_rTensor_sub_eq {A M : Type*} [CommSemiring A] [Algebra A R] [AddCommMonoid M]
    [Module A M] (w : Overlap f g ⊗[A] M) : ∃ s t,
    ((leftToOverlap f g).restrictScalars A).toLinearMap.rTensor M s -
      ((rightToOverlap f g).restrictScalars A).toLinearMap.rTensor M t = w := by
  obtain ⟨⟨s, t⟩, h⟩ := LinearMap.coprod_rTensor_surjective M (surjective_coprod f g A) w
  exact ⟨s, -t, by simpa using h⟩

variable {f g} in
/-- Elements of the two charts tensored with `M` have the same restriction to the overlap tensored
with `M` if and only if they come from one element of `R ⊗[A] M`. -/
theorem rTensor_leftToOverlap_eq_rTensor_rightToOverlap_iff {A M : Type*} [CommRing A]
    [Algebra A R] [AddCommGroup M] [Module A M]
    {s : AdjoinRoot (C g * X - C f) ⊗[A] M} {t : AdjoinRoot (C f * X - C g) ⊗[A] M} :
    ((leftToOverlap f g).restrictScalars A).toLinearMap.rTensor M s =
        ((rightToOverlap f g).restrictScalars A).toLinearMap.rTensor M t ↔
      ∃ r : R ⊗[A] M, ((Algebra.ofId R _).restrictScalars A).toLinearMap.rTensor M r = s ∧
        ((Algebra.ofId R _).restrictScalars A).toLinearMap.rTensor M r = t := by
  have h : Function.Exact
      (((Algebra.ofId R (AdjoinRoot (C g * X - C f))).restrictScalars A).toLinearMap.prod
        (-((Algebra.ofId R (AdjoinRoot (C f * X - C g))).restrictScalars A).toLinearMap))
      (((leftToOverlap f g).restrictScalars A).toLinearMap.coprod
        ((rightToOverlap f g).restrictScalars A).toLinearMap) := fun ⟨s, t⟩ ↦ by
    simpa [eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero, Algebra.ofId_apply] using
      leftToOverlap_eq_rightToOverlap_iff (s := s) (t := -t)
  simpa [← sub_eq_add_neg, sub_eq_zero] using
    h.prod_rTensor_coprod_rTensor M (surjective_coprod f g A) (s, -t)

/-- Every homomorphism from `R` to a valuation ring, for instance to a field, extends to one of the
two charts. -/
theorem nonempty_algHom_or_nonempty_algHom (V : Type*) [CommRing V] [PreValuationRing V]
    [Algebra R V] : Nonempty (AdjoinRoot (C g * X - C f) →ₐ[R] V) ∨
      Nonempty (AdjoinRoot (C f * X - C g) →ₐ[R] V) := by
  rcases ValuationRing.dvd_total (algebraMap R V g) (algebraMap R V f) with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact .inl ⟨(AdjoinRoot.algHomEquiv V _).symm ⟨x, by simp [hx]⟩⟩
  · exact .inr ⟨(AdjoinRoot.algHomEquiv V _).symm ⟨y, by simp [hy]⟩⟩

/-- The spectra of the two charts cover the spectrum of `R`. -/
theorem range_comap_union_range_comap :
    Set.range (comap (algebraMap R (AdjoinRoot (C g * X - C f)))) ∪
      Set.range (comap (algebraMap R (AdjoinRoot (C f * X - C g)))) = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  have key {S : Type _} [CommRing S] [Algebra R S] (ψ : S →ₐ[R] p.asIdeal.ResidueField) :
      p ∈ Set.range (comap (algebraMap R S)) :=
    p.nontrivial_iff_mem_rangeComap.mp (Algebra.TensorProduct.lift
      (AlgHom.id p.asIdeal.ResidueField _) ψ fun _ _ ↦ .all _ _).toRingHom.domain_nontrivial
  exact (nonempty_algHom_or_nonempty_algHom f g p.asIdeal.ResidueField).imp
    (fun ⟨ψ⟩ ↦ key ψ) fun ⟨ψ⟩ ↦ key ψ

variable {f g} in
/-- An element of a base change `R ⊗[A] B` which vanishes on both charts is nilpotent. -/
theorem isNilpotent_of_map_eq_zero {A B : Type*} [CommSemiring A] [Algebra A R] [CommSemiring B]
    [Algebra A B] {c : R ⊗[A] B}
    (h₁ : Algebra.TensorProduct.map
      ((Algebra.ofId R (AdjoinRoot (C g * X - C f))).restrictScalars A) (AlgHom.id A B) c = 0)
    (h₂ : Algebra.TensorProduct.map
      ((Algebra.ofId R (AdjoinRoot (C f * X - C g))).restrictScalars A) (AlgHom.id A B) c = 0) :
    IsNilpotent c :=
  Algebra.TensorProduct.isNilpotent_of_forall_map_eq_zero
    (S := fun b : Bool ↦ AdjoinRoot (bif b then C g * X - C f else C f * X - C g))
    (fun p ↦ Bool.exists_bool.mpr
      ((range_comap_union_range_comap f g).symm.subset (Set.mem_univ p)).symm)
    (Bool.forall_bool.mpr ⟨h₂, h₁⟩)

end TauCeti.LinearFormCharts
