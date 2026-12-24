/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.AlgComplex.Basic

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.Algebra.Algebra.Subalgebra.Compact
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.AdjoinRoot.LinearFormCharts
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Valuation.ValuationRing.Induction

/-!
# Complexes of algebras which are exact up to Frobenius

Let `L` be a complex `K 0 → K 1 → ⋯` of algebras over a ring `A` in which a prime `p` vanishes, with
differentials as in `TauCeti.AlgComplex`. Then the differentials commute with the Frobenius, so the
`p ^ e`-th power of a cocycle is a cocycle. The complex is called exact up to Frobenius if every
cocycle in positive degree has a `p ^ e`-th power which is a coboundary. For complexes of perfect
algebras this is ordinary exactness in positive degrees.

The main theorem, `TauCeti.AlgComplex.ValExact.frobExact`, says that this can be checked on
valuation rings: if `K 0 = 0` and `V ⊗[A] L` is exact up to Frobenius for every valuation ring `V`
over `A`, then so is `L`. There is no finiteness condition on `A` or on the terms of `L`, and no
flatness condition. The theorem applies to the augmented Amitsur complex of a v-cover, since a
v-cover of a valuation ring has a section after a faithfully flat extension of valuation rings. In
this way it gives the vanishing of the higher v-cohomology of the structure sheaf of an affine
perfect scheme, which is the case `n = 1` of [BS17, Theorem 4.1 (i)].

## Outline of the proof

Let `z` be a cocycle of degree `i + 1`. By valuative induction (`TauCeti.ValuativePred.holds`), it
suffices to study the property of an `A`-algebra `R` that `z` becomes a coboundary over `R` up to
Frobenius. The main point is to deduce it for `R` from the two affine charts `S₁` and `S₂` of the
closed subscheme `g X = f Y` of the projective line over `R`. By induction on the degree, two
cochains over `S₁` and `S₂` with coboundary `z ^ p ^ e` can be changed so that they agree on the
overlap of the charts. Then they come from one cochain over `R`, whose coboundary differs from
`z ^ p ^ e` by an element which vanishes on both charts. Such an element is nilpotent, so it is
killed by a power of the Frobenius. Only the right exactness of the tensor product is used here.

## Main definitions

* `TauCeti.AlgComplex.FrobExact`: exactness up to Frobenius.
* `TauCeti.AlgComplex.ValExact`: exactness up to Frobenius over all valuation rings.

## Main results

* `TauCeti.AlgComplex.ValExact.frobExact`: if `K 0 = 0`, then exactness up to Frobenius over
  valuation rings implies exactness up to Frobenius.
* `TauCeti.AlgComplex.ValExact.baseChange`: exactness up to Frobenius over valuation rings is stable
  under base change. So in the situation of the theorem `R ⊗[A] L` is exact up to Frobenius for
  every `A`-algebra `R`.

## References

* [BS17] B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent.
  Math. 209 (2017), Section 4.
-/

public section

universe u v w

open Polynomial TensorProduct

namespace TauCeti.AlgComplex

variable {A : Type u} [CommRing A]

/-- A complex `K 0 → K 1 → ⋯` of algebras is exact up to Frobenius if every cocycle in positive
degree has a `p ^ e`-th power which is a coboundary. -/
def FrobExact (L : AlgComplex.{u, v} A) (p : ℕ) : Prop :=
  ∀ (n : ℕ) (z : L.K (n + 1)), L.d (n + 1) z = 0 → ∃ (e : ℕ) (y : L.K n), L.d n y = z ^ p ^ e

/-- A complex `L` of `A`-algebras is exact up to Frobenius over valuation rings if `V ⊗[A] L` is
exact up to Frobenius for every valuation ring `V` over `A`. -/
def ValExact (L : AlgComplex.{u, v} A) (p : ℕ) : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra A V],
    (L.baseChange V).FrobExact p

variable {L : AlgComplex.{u, v} A} {p : ℕ}

/-- The definition of exactness up to Frobenius. -/
theorem frobExact_iff : L.FrobExact p ↔ ∀ (n : ℕ) (z : L.K (n + 1)), L.d (n + 1) z = 0 →
    ∃ (e : ℕ) (y : L.K n), L.d n y = z ^ p ^ e :=
  .rfl

/-- The definition of exactness up to Frobenius over valuation rings. -/
theorem valExact_iff : L.ValExact p ↔
    ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra A V],
      (L.baseChange V).FrobExact p :=
  .rfl

/-- Exactness up to Frobenius is invariant under isomorphisms of complexes of rings. -/
theorem FrobExact.of_ringEquiv {A' : Type*} [CommRing A'] {L' : AlgComplex A'}
    (h : L.FrobExact p) (e : ∀ n, L.K n ≃+* L'.K n)
    (he : ∀ n x, e (n + 1) (L.d n x) = L'.d n (e n x)) : L'.FrobExact p := by
  intro n z hz
  obtain ⟨k, y, hy⟩ := h n ((e (n + 1)).symm z) <| (e (n + 2)).injective <| by
    rw [he, RingEquiv.apply_symm_apply, hz, map_zero]
  exact ⟨k, e n y, by rw [← he, hy, map_pow, RingEquiv.apply_symm_apply]⟩

/-- Exactness up to Frobenius over valuation rings is stable under base change. -/
theorem ValExact.baseChange (h : L.ValExact p) (R : Type u) [CommRing R] [Algebra A R] :
    (L.baseChange R).ValExact p := by
  intro V _ _ _ _
  let _ : Algebra A V := Algebra.compHom V (algebraMap A R)
  have : IsScalarTower A R V := .of_algebraMap_eq fun _ ↦ rfl
  let e (n : ℕ) : V ⊗[R] (R ⊗[A] L.K n) ≃ₐ[V] V ⊗[A] L.K n :=
    Algebra.TensorProduct.cancelBaseChange A R V V (L.K n)
  have he (n : ℕ) : ((L.baseChange R).baseChange V).d n ∘ₗ (e n).symm.toLinearMap =
      (e (n + 1)).symm.toLinearMap ∘ₗ (L.baseChange V).d n := by
    ext x
    simp [e]
  exact (h V).of_ringEquiv (fun n ↦ (e n).symm.toRingEquiv) fun n x ↦
    (LinearMap.congr_fun (he n) x).symm

/-- If a natural number vanishes in `A`, then it vanishes in every `A`-algebra. -/
private theorem natCast_eq_zero (hp : (p : A) = 0) (B : Type*) [CommRing B] [Algebra A B] :
    (p : B) = 0 := by
  simpa using congrArg (algebraMap A B) hp

/-- If `z` is the coboundary of `y` up to a nilpotent element, then a `p ^ e`-th power of `z` is the
coboundary of the same power of `y`. -/
theorem exists_d_pow_eq_pow_of_isNilpotent [Fact p.Prime] (hp : (p : A) = 0) {n : ℕ} {y : L.K n}
    {z : L.K (n + 1)} (h : IsNilpotent (z - L.d n y)) :
    ∃ e : ℕ, L.d n (y ^ p ^ e) = z ^ p ^ e := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  have := iterate_map_sub (powRingHom _ p (natCast_eq_zero hp (L.K (n + 1)))) e z (L.d n y)
  rw [iterate_powRingHom, pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le he,
    iterate_powRingHom, iterate_powRingHom, ← L.d_pow hp] at this
  exact (sub_eq_zero.mp this.symm).symm

/-! ### Change of the base ring -/

section Map

variable (L) {R S : Type*} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]

/-- The homomorphism from `R ⊗[A] L` to `S ⊗[A] L` induced by a homomorphism `R → S`. -/
private noncomputable abbrev map (f : R →ₐ[A] S) (n : ℕ) : R ⊗[A] L.K n →ₐ[A] S ⊗[A] L.K n :=
  Algebra.TensorProduct.map f (AlgHom.id A _)

/-- The homomorphism from `R ⊗[A] L` to `S ⊗[A] L` commutes with the differentials. -/
private theorem map_d (f : R →ₐ[A] S) (n : ℕ) (x : R ⊗[A] L.K n) :
    L.map f (n + 1) ((L.d n).baseChange R x) = (L.d n).baseChange S (L.map f n x) := by
  simp only [← AlgHom.rTensor_toLinearMap_apply, LinearMap.baseChange_eq_lTensor,
    LinearMap.lTensor_rTensor_comm]

variable {L} in
/-- If `d x = (1 ⊗ z) ^ p ^ e`, then `d (x ^ p ^ k) = (1 ⊗ z) ^ p ^ (e + k)`. -/
private theorem baseChange_d_pow [Fact p.Prime] (hp : (p : A) = 0) {n e : ℕ} {x : R ⊗[A] L.K n}
    {z : L.K (n + 1)} (h : (L.d n).baseChange R x = (1 ⊗ₜ z) ^ p ^ e) (k : ℕ) :
    (L.d n).baseChange R (x ^ p ^ k) = (1 ⊗ₜ z) ^ p ^ (e + k) := by
  rw [pow_add, pow_mul, ← h]
  exact (L.baseChange R).d_pow (natCast_eq_zero hp R) n k x

end Map

/-- The cochain `z` of degree `n + 1` becomes a coboundary over `R` up to Frobenius. -/
private def IsBoundaryOver (L : AlgComplex.{u, v} A) (p : ℕ) {n : ℕ} (z : L.K (n + 1))
    (R : Type*) [CommRing R] [Algebra A R] : Prop :=
  ∃ (e : ℕ) (y : R ⊗[A] L.K n), (L.d n).baseChange R y = (1 ⊗ₜ z) ^ p ^ e

namespace IsBoundaryOver

variable {n : ℕ} {z : L.K (n + 1)} {R S : Type*} [CommRing R] [CommRing S] [Algebra A R]
  [Algebra A S]

/-- Being a coboundary up to Frobenius passes along homomorphisms of `A`-algebras. -/
private theorem of_algHom (h : L.IsBoundaryOver p z R) (f : R →ₐ[A] S) :
    L.IsBoundaryOver p z S := by
  obtain ⟨e, y, h⟩ := h
  exact ⟨e, L.map f n y, by rw [← map_d, h]; simp⟩

/-- `z` becomes a coboundary up to Frobenius over `R ⧸ I` if and only if some `z ^ p ^ e` is a
coboundary over `R` up to an element of the ideal generated by `I`. -/
private theorem quotient_iff (I : Ideal R) : L.IsBoundaryOver p z (R ⧸ I) ↔
    ∃ (e : ℕ) (y : R ⊗[A] L.K n), (1 ⊗ₜ z) ^ p ^ e - (L.d n).baseChange R y ∈
      I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[A] L.K (n + 1)) := by
  have hmk := Ideal.Quotient.mkₐ_surjective A I
  have hker (c : R ⊗[A] L.K (n + 1)) : L.map (Ideal.Quotient.mkₐ A I) (n + 1) c = 0 ↔
      c ∈ I.map (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[A] L.K (n + 1)) := by
    have h := Algebra.TensorProduct.rTensor_ker (R := A) (S := A) (C := L.K (n + 1))
      (Ideal.Quotient.mkₐ A I) hmk
    rw [Ideal.Quotient.mkₐ_ker] at h
    rw [← h, RingHom.mem_ker, RingHom.coe_coe]
  simp only [← hker, map_sub, map_d, sub_eq_zero, map_pow, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply]
  refine exists_congr fun e ↦ ?_
  rw [(Algebra.TensorProduct.map_surjective _ (AlgHom.id A (L.K n)) hmk
    Function.surjective_id).exists]
  exact exists_congr fun y ↦ eq_comm

/-- If `z ^ p ^ e` is a coboundary over `R` up to a nilpotent element, then `z` becomes a coboundary
over `R` up to Frobenius. -/
private theorem of_isNilpotent [Fact p.Prime] (hp : (p : A) = 0) {e : ℕ} {y : R ⊗[A] L.K n}
    (h : IsNilpotent ((1 ⊗ₜ z) ^ p ^ e - (L.d n).baseChange R y)) : L.IsBoundaryOver p z R := by
  obtain ⟨k, hy⟩ := exists_d_pow_eq_pow_of_isNilpotent (L := L.baseChange R)
    (natCast_eq_zero hp R) h
  exact ⟨e + k, _, by rw [hy, pow_add, pow_mul]⟩

/-- Being a coboundary up to Frobenius can be checked modulo an ideal of nilpotent elements. -/
private theorem of_quotient_of_le_nilradical [Fact p.Prime] (hp : (p : A) = 0) {I : Ideal R}
    (hI : I ≤ nilradical R) (h : L.IsBoundaryOver p z (R ⧸ I)) : L.IsBoundaryOver p z R := by
  obtain ⟨e, y, h⟩ := (quotient_iff I).mp h
  have hnil : IsNilpotent ((1 ⊗ₜ z) ^ p ^ e - (L.d n).baseChange R y) := by
    refine mem_nilradical.mp (Ideal.map_le_iff_le_comap.mpr (fun a ha ↦ ?_) h)
    exact mem_nilradical.mpr ((mem_nilradical.mp (hI ha)).map _)
  exact of_isNilpotent hp hnil

/-- If `z` becomes a coboundary up to Frobenius modulo the union of a directed set of ideals, then
it does so modulo one of them. -/
private theorem exists_quotient_of_sSup {c : Set (Ideal R)} (hc : c.Nonempty)
    (hdir : DirectedOn (· ≤ ·) c) (h : L.IsBoundaryOver p z (R ⧸ sSup c)) :
    ∃ I ∈ c, L.IsBoundaryOver p z (R ⧸ I) := by
  obtain ⟨e, y, h⟩ := (quotient_iff _).mp h
  rw [(Ideal.gc_map_comap _).l_sSup, ← sSup_image, Submodule.mem_sSup_of_directed (hc.image _)
    (directedOn_image.mpr (hdir.mono fun _ _ ↦ Ideal.map_mono)), Set.exists_mem_image] at h
  obtain ⟨I, hI, h⟩ := h
  exact ⟨I, hI, (quotient_iff I).mpr ⟨e, y, h⟩⟩

/-- If `z` becomes a coboundary up to Frobenius over `R`, then it does so over a finitely generated
subalgebra. -/
private theorem exists_fg (h : L.IsBoundaryOver p z R) :
    ∃ B : Subalgebra A R, B.FG ∧ L.IsBoundaryOver p z B := by
  obtain ⟨e, y, h⟩ := h
  obtain ⟨B, hB, y, rfl⟩ := TensorProduct.Algebra.exists_of_fg y
  rw [AlgHom.rTensor_toLinearMap_apply, ← map_d] at h
  obtain ⟨B', hBB', hB', h⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq hB
    (t := (L.d n).baseChange B y) (t' := (1 ⊗ₜ z) ^ p ^ e) (by
      rw [AlgHom.rTensor_toLinearMap_apply, AlgHom.rTensor_toLinearMap_apply, h]; simp)
  refine ⟨B', hB', e, L.map (Subalgebra.inclusion hBB') n y, ?_⟩
  rw [← map_d, ← AlgHom.rTensor_toLinearMap_apply, h, AlgHom.rTensor_toLinearMap_apply]
  simp

/-- If `z` becomes a coboundary up to Frobenius over the union of a directed set of subalgebras,
then it does so over one of them. -/
private theorem exists_subalgebra_of_sSup {c : Set (Subalgebra A R)} (hc : c.Nonempty)
    (hdir : DirectedOn (· ≤ ·) c) (h : L.IsBoundaryOver p z (sSup c : Subalgebra A R)) :
    ∃ B ∈ c, L.IsBoundaryOver p z B := by
  obtain ⟨B, hB, h⟩ := h.exists_fg
  obtain ⟨B', hB', hle⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp
    ((Subalgebra.fg_iff_isCompactElement _).mp (hB.map (sSup c).val)) c hc hdir (by
      rintro _ ⟨x, -, rfl⟩; exact x.property)
  exact ⟨B', hB', h.of_algHom (((sSup c).val.comp B.val).codRestrict B' fun x ↦
    hle ⟨x, x.property, rfl⟩)⟩

end IsBoundaryOver

/-! ### Gluing along a pair of charts -/

/-- Exactness up to Frobenius of all base changes of `L` in degree `n`, where `L` is extended by
zero to negative degrees. This is the hypothesis of the induction on the degree. -/
private def LowExact (L : AlgComplex.{u, v} A) (p : ℕ) : ℕ → Prop
  | 0 => Subsingleton (L.K 0)
  | n + 1 => ∀ (R : Type u) [CommRing R] [Algebra A R] (z : R ⊗[A] L.K (n + 1)),
      (L.d (n + 1)).baseChange R z = 0 →
        ∃ (e : ℕ) (y : R ⊗[A] L.K n), (L.d n).baseChange R y = z ^ p ^ e

/-- Let `j₁ : S₁ → T` and `j₂ : S₂ → T` be homomorphisms such that every cochain over `T` is a
difference of cochains over `S₁` and over `S₂`. If `z` becomes a coboundary up to Frobenius over
`S₁` and over `S₂`, then it is the coboundary of cochains over `S₁` and `S₂` which agree over `T`,
for a common power of the Frobenius. -/
private theorem exists_map_eq_map [Fact p.Prime] (hp : (p : A) = 0) {n : ℕ} (hL : L.LowExact p n)
    {z : L.K (n + 1)} {S₁ S₂ T : Type u} [CommRing S₁] [CommRing S₂] [CommRing T] [Algebra A S₁]
    [Algebra A S₂] [Algebra A T] {j₁ : S₁ →ₐ[A] T} {j₂ : S₂ →ₐ[A] T}
    (hj : ∀ m (w : T ⊗[A] L.K m), ∃ w₁ w₂, L.map j₁ m w₁ - L.map j₂ m w₂ = w)
    (h₁ : L.IsBoundaryOver p z S₁) (h₂ : L.IsBoundaryOver p z S₂) :
    ∃ e y₁ y₂, (L.d n).baseChange S₁ y₁ = (1 ⊗ₜ z) ^ p ^ e ∧
      (L.d n).baseChange S₂ y₂ = (1 ⊗ₜ z) ^ p ^ e ∧ L.map j₁ n y₁ = L.map j₂ n y₂ := by
  obtain ⟨e₁, y₁, h₁⟩ := h₁
  obtain ⟨e₂, y₂, h₂⟩ := h₂
  -- Raise both cochains to powers to reach the same power of `z`.
  replace h₁ := baseChange_d_pow hp h₁ e₂
  replace h₂ := baseChange_d_pow hp h₂ e₁
  rw [add_comm e₂] at h₂
  generalize y₁ ^ p ^ e₂ = y₁ at h₁
  generalize y₂ ^ p ^ e₁ = y₂ at h₂
  cases n with
  | zero =>
    have : Subsingleton (L.K 0) := hL
    exact ⟨_, y₁, y₂, h₁, h₂, Subsingleton.elim _ _⟩
  | succ m =>
    -- The difference over `T` is a cocycle, hence a coboundary `d w` up to Frobenius.
    obtain ⟨k, w, hw⟩ := hL T (L.map j₁ _ y₁ - L.map j₂ _ y₂) (by
      rw [map_sub, ← map_d, ← map_d, h₁, h₂]; simp)
    obtain ⟨w₁, w₂, rfl⟩ := hj m w
    refine ⟨e₁ + e₂ + k, y₁ ^ p ^ k - (L.d m).baseChange S₁ w₁,
      y₂ ^ p ^ k - (L.d m).baseChange S₂ w₂, ?_, ?_, ?_⟩
    · rw [map_sub, baseChange_d_pow hp h₁, (L.baseChange S₁).d_d, sub_zero]
    · rw [map_sub, baseChange_d_pow hp h₂, (L.baseChange S₂).d_d, sub_zero]
    · have := iterate_map_sub (powRingHom _ p (natCast_eq_zero hp (T ⊗[A] L.K (m + 1)))) k
        (L.map j₁ _ y₁) (L.map j₂ _ y₂)
      simp only [iterate_powRingHom, ← hw, map_sub, ← map_pow, ← map_d] at this
      rw [map_sub, map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp this.symm

open LinearFormCharts in
/-- If `z` becomes a coboundary up to Frobenius on both affine charts of the closed subscheme
`g X = f Y` of the projective line over `R`, then it does so over `R`. -/
private theorem isBoundaryOver_of_charts [Fact p.Prime] (hp : (p : A) = 0) {n : ℕ}
    (hL : L.LowExact p n) {z : L.K (n + 1)} {R : Type u} [CommRing R] [Algebra A R] {f g : R}
    (h₁ : L.IsBoundaryOver p z (AdjoinRoot (C g * X - C f)))
    (h₂ : L.IsBoundaryOver p z (AdjoinRoot (C f * X - C g))) : L.IsBoundaryOver p z R := by
  obtain ⟨e, y₁, y₂, h₁, h₂, h⟩ := exists_map_eq_map hp hL
    (j₁ := (leftToOverlap f g).restrictScalars A) (j₂ := (rightToOverlap f g).restrictScalars A)
    (fun m w ↦ by simpa only [AlgHom.rTensor_toLinearMap_apply] using exists_rTensor_sub_eq w) h₁ h₂
  rw [← AlgHom.rTensor_toLinearMap_apply, ← AlgHom.rTensor_toLinearMap_apply,
    rTensor_leftToOverlap_eq_rTensor_rightToOverlap_iff] at h
  obtain ⟨y, rfl, rfl⟩ := h
  rw [AlgHom.rTensor_toLinearMap_apply, ← map_d] at h₁ h₂
  exact .of_isNilpotent hp (e := e) (y := y) <| isNilpotent_of_map_eq_zero (f := f) (g := g)
    (by rw [map_sub, h₁]; simp) (by rw [map_sub, h₂]; simp)

/-! ### Exactness from exactness over valuation rings -/

/-- The step of the induction on the degree: under the induction hypothesis, a cocycle of degree
`n + 1` has a `p ^ e`-th power which is a coboundary. -/
private theorem ValExact.exists_d_eq_pow [Fact p.Prime] (hp : (p : A) = 0) (h : L.ValExact p)
    {n : ℕ} (hL : L.LowExact p n) (z : L.K (n + 1)) (hz : L.d (n + 1) z = 0) :
    ∃ (e : ℕ) (y : L.K n), L.d n y = z ^ p ^ e := by
  have hD : ValuativePred A (fun R _ _ ↦ L.IsBoundaryOver p z R) := {
    mono _ _ _ _ _ _ f h := h.of_algHom f
    zero R _ _ _ :=
      have : Subsingleton (R ⊗[A] L.K (n + 1)) := Module.subsingleton R _
      ⟨0, 0, Subsingleton.elim _ _⟩
    nil _ _ _ _ hI h := h.of_quotient_of_le_nilradical hp hI
    quot _ _ _ _ hc hdir h := h.exists_quotient_of_sSup hc hdir
    union _ _ _ _ hc hdir h := h.exists_subalgebra_of_sSup hc hdir
    chart _ _ _ _ _ h₁ h₂ := isBoundaryOver_of_charts hp hL h₁ h₂
    val V _ _ _ _ := h V n (1 ⊗ₜ z) (by simp [hz]) }
  obtain ⟨e, y, h⟩ := hD.holds
  refine ⟨e, TensorProduct.lid A _ y, ?_⟩
  rw [← LinearMap.lid_lTensor_apply, ← LinearMap.baseChange_eq_lTensor, h]
  simp

/-- The induction hypothesis in degree `n + 1` for `L` follows from the one in degree `n` for the
base changes of `L`. -/
private theorem lowExact_succ [Fact p.Prime] (hp : (p : A) = 0) (h : L.ValExact p) {n : ℕ}
    (hL : ∀ (R : Type u) [CommRing R] [Algebra A R], (L.baseChange R).LowExact p n) :
    L.LowExact p (n + 1) :=
  fun R _ _ ↦ (h.baseChange R).exists_d_eq_pow (natCast_eq_zero hp R) (hL R)

/-- The induction on the degree. It runs over all rings `A`, and over complexes in a universe which
is stable under base change. -/
private theorem lowExact [Fact p.Prime] (n : ℕ) : ∀ {A : Type u} [CommRing A]
    {L : AlgComplex.{u, max u v} A}, (p : A) = 0 → Subsingleton (L.K 0) → L.ValExact p →
      L.LowExact p n := by
  induction n with
  | zero => exact fun _ h₀ _ ↦ h₀
  | succ n ih =>
    exact fun hp h₀ h ↦ lowExact_succ hp h fun R _ _ ↦
      ih (natCast_eq_zero hp R) inferInstance (h.baseChange R)

/-- **Exactness up to Frobenius can be checked on valuation rings.** Let `p` be a prime which
vanishes in `A`, and let `K 0 → K 1 → ⋯` be a complex of `A`-algebras with `K 0 = 0`. If it is exact
up to Frobenius after base change to every valuation ring over `A`, then it is exact up to
Frobenius.

The condition `K 0 = 0` cannot be dropped. For `A = 𝔽_p[x, y]` the complex
`A[1/x] × A[1/y] → A[1/(x y)] → 0` is exact in degree one over every valuation ring `V`, since `x`
divides `y` in `V` or conversely, but no positive power of `1/(x y)` is a coboundary. -/
theorem ValExact.frobExact [Fact p.Prime] (h : L.ValExact p) (hp : (p : A) = 0)
    (h₀ : Subsingleton (L.K 0)) : L.FrobExact p
  | 0 => h.exists_d_eq_pow hp h₀
  | n + 1 => h.exists_d_eq_pow hp <| lowExact_succ hp h fun R _ _ ↦
      lowExact.{u, max u v} n (natCast_eq_zero hp R) inferInstance (h.baseChange R)

end TauCeti.AlgComplex
