/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Valuative induction

Let `A` be a commutative ring and `D` a property of `A`-algebras. This file gives conditions under
which `D A` follows from `D V` for all valuation rings `V` over `A`. They are collected in
`TauCeti.ValuativePred A D`:

* `D` passes along algebra homomorphisms, and holds for the zero ring;
* `D` can be checked modulo an ideal of nilpotent elements;
* `D` is finitary: if it holds for the quotient by a directed union of ideals, or for a directed
  union of subalgebras of a field, then it holds at some stage;
* `D R` follows from `D` for the two algebras `R[x] ⧸ (g x - f)` and `R[y] ⧸ (f y - g)`, the affine
  charts of the closed subscheme `g X = f Y` of the projective line over `R`;
* `D V` holds for every valuation ring `V` over `A`.

The conclusion is `TauCeti.ValuativePred.holds`. No finiteness condition on `A` is needed, and `V`
may have any rank. Typically `D R` says that a fixed class over `A` vanishes after base change
to `R`. For example, statements on the v-covers of Bhatt and Scholze, which are defined by lifting
homomorphisms to valuation rings, can in this way be reduced to v-covers of valuation rings.

## Outline of the proof

Suppose that `D A` fails. If `u v = 0` in an algebra `R`, then `u` is nilpotent on the first chart
of `(u, v)` and `v` on the second, so `D R` follows from `D (R ⧸ u)` and `D (R ⧸ v)`. Hence an
ideal `P` which is maximal among those with `D (A ⧸ P)` false is prime. Let `K` be its residue
field, and `R` a maximal subalgebra of `K` with `D R` false. For a fraction `z = f / g` in `K`,
one of the charts of `(f, g)` over `R` violates `D`, say the first. The kernel of its map to `K`
consists of `g`-power torsion, and `D` holds modulo each power of `g` by the maximality of `P`. It
follows that `D` fails for the image `R[z]`, so that `z ∈ R` by the maximality of `R`. Thus `R` is
a valuation ring, a contradiction.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 2, for v-covers.
-/

public section

universe u

open Polynomial

namespace TauCeti

/-- The conditions on a property `D` of `A`-algebras under which `D A` can be checked on the
valuation rings over `A`; see `TauCeti.ValuativePred.holds`. -/
structure ValuativePred (A : Type u) [CommRing A]
    (D : ∀ (R : Type u) [CommRing R] [Algebra A R], Prop) : Prop where
  /-- `D` passes along homomorphisms of `A`-algebras. -/
  mono : ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra A R] [Algebra A S],
    (R →ₐ[A] S) → D R → D S
  /-- `D` holds for the zero ring. -/
  zero : ∀ (R : Type u) [CommRing R] [Algebra A R] [Subsingleton R], D R
  /-- `D` can be checked modulo an ideal of nilpotent elements. -/
  nil : ∀ (R : Type u) [CommRing R] [Algebra A R] (I : Ideal R), I ≤ nilradical R →
    D (R ⧸ I) → D R
  /-- If `D` holds modulo the union of a directed set of ideals, it holds modulo one of them. -/
  quot : ∀ (R : Type u) [CommRing R] [Algebra A R] (c : Set (Ideal R)), c.Nonempty →
    DirectedOn (· ≤ ·) c → D (R ⧸ sSup c) → ∃ I ∈ c, D (R ⧸ I)
  /-- If `D` holds for the union of a directed set of subalgebras of a field, it holds for one of
  them. -/
  union : ∀ (K : Type u) [Field K] [Algebra A K] (c : Set (Subalgebra A K)), c.Nonempty →
    DirectedOn (· ≤ ·) c → D (sSup c : Subalgebra A K) → ∃ B ∈ c, D B
  /-- `D` can be checked on the two affine charts of the closed subscheme `g X = f Y` of the
  projective line. -/
  chart : ∀ (R : Type u) [CommRing R] [Algebra A R] (f g : R),
    D (AdjoinRoot (C g * X - C f)) → D (AdjoinRoot (C f * X - C g)) → D R
  /-- `D` holds for valuation rings. -/
  val : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra A V], D V

namespace ValuativePred

variable {A : Type u} [CommRing A] {D : ∀ (R : Type u) [CommRing R] [Algebra A R], Prop}
  (h : ValuativePred A D)

include h

/-! ### Products equal to zero -/

/-- If `u * v = 0`, then `u` is nilpotent on the chart `v x = u`, so `D` holds there as soon as it
holds for `R ⧸ u`. -/
private theorem adjoinRoot_of_quotient {R : Type u} [CommRing R] [Algebra A R] {u v : R}
    (huv : u * v = 0) (hu : D (R ⧸ Ideal.span {u})) : D (AdjoinRoot (C v * X - C u)) := by
  have hdvd : AdjoinRoot.of (C v * X - C u) v ∣ AdjoinRoot.of _ u := by
    rw [← Ideal.mem_span_singleton, ← AdjoinRoot.map_span_pair_C_mul_X_sub_C]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
  refine h.nil _ ((Ideal.span {u}).map (algebraMap R _)) ?_
    (h.mono _ _ (Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom A R _) Ideal.le_comap_map) hu)
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, mem_nilradical]
  refine ⟨2, ?_⟩
  rw [AdjoinRoot.algebraMap_eq, sq]
  exact zero_dvd_iff.mp (by simpa [← map_mul, huv] using mul_dvd_mul_left (AdjoinRoot.of _ u) hdvd)

/-- If `u * v ∈ I`, then `D (R ⧸ I)` follows from `D` modulo `I + (u)` and modulo `I + (v)`. -/
private theorem quotient_of_mul_mem {R : Type u} [CommRing R] [Algebra A R] {I : Ideal R} {u v : R}
    (huv : u * v ∈ I) (hu : D (R ⧸ (I ⊔ Ideal.span {u}))) (hv : D (R ⧸ (I ⊔ Ideal.span {v}))) :
    D (R ⧸ I) := by
  have key (w : R) (hw : D (R ⧸ (I ⊔ Ideal.span {w}))) :
      D ((R ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I w}) := by
    have e := (DoubleQuot.quotQuotEquivQuotSupₐ A I (Ideal.span {w})).symm
    rw [Ideal.map_span, Set.image_singleton] at e
    exact h.mono _ _ e.toAlgHom hw
  have h0 : Ideal.Quotient.mk I u * Ideal.Quotient.mk I v = 0 := by
    rwa [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact h.chart _ _ _ (h.adjoinRoot_of_quotient h0 (key u hu))
    (h.adjoinRoot_of_quotient (mul_comm (Ideal.Quotient.mk I u) _ ▸ h0) (key v hv))

/-! ### Maximal counterexamples -/

/-- If `D R` fails, there is a maximal ideal among those contained in `J` for whose quotient `D`
fails. -/
private theorem exists_maximal_ideal {R : Type u} [CommRing R] [Algebra A R] (hR : ¬ D R)
    (J : Ideal R) : ∃ I : Ideal R, Maximal (fun I ↦ I ≤ J ∧ ¬ D (R ⧸ I)) I := by
  obtain ⟨I, -, hI⟩ := zorn_le_nonempty₀ {I : Ideal R | I ≤ J ∧ ¬ D (R ⧸ I)}
    (fun c hc hch y hy ↦ ⟨sSup c, ⟨sSup_le fun I hI ↦ (hc hI).1, fun hD ↦ by
      obtain ⟨I, hI, hDI⟩ := h.quot R c ⟨y, hy⟩ hch.directedOn hD
      exact (hc hI).2 hDI⟩, fun I hI ↦ le_sSup hI⟩) ⊥
    ⟨bot_le, fun hb ↦ hR (h.mono _ _ (AlgEquiv.quotientBot A R).toAlgHom hb)⟩
  exact ⟨I, hI⟩

/-- An ideal which is maximal among those for whose quotient `D` fails is prime. -/
private theorem isPrime_of_maximal {P : Ideal A} (hP : Maximal (fun I ↦ I ≤ ⊤ ∧ ¬ D (A ⧸ I)) P) :
    P.IsPrime := by
  refine ⟨fun ht ↦ hP.1.2 ?_, fun {a b} hab ↦ ?_⟩
  · have := Ideal.Quotient.subsingleton_iff.mpr ht
    exact h.zero _
  · by_contra! hab'
    have key (c : A) (hc : c ∉ P) : D (A ⧸ (P ⊔ Ideal.span {c})) := by
      by_contra hD
      exact hc (hP.2 ⟨le_top, hD⟩ le_sup_left
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)))
    exact hP.1.2 (h.quotient_of_mul_mem hab (key a hab'.1) (key b hab'.2))

/-- If `D` fails for some subalgebra of a field, there is a maximal such subalgebra. -/
private theorem exists_maximal_subalgebra {K : Type u} [Field K] [Algebra A K]
    {B : Subalgebra A K} (hB : ¬ D B) :
    ∃ R : Subalgebra A K, Maximal (fun B : Subalgebra A K ↦ ¬ D B) R := by
  obtain ⟨R, -, hR⟩ := zorn_le_nonempty₀ {B : Subalgebra A K | ¬ D B}
    (fun c hc hch y hy ↦ ⟨sSup c, fun hD ↦ by
      obtain ⟨B, hB, hDB⟩ := h.union K c ⟨y, hy⟩ hch.directedOn hD
      exact hc hB hDB, fun I hI ↦ le_sSup hI⟩) B hB
  exact ⟨R, hR⟩

/-! ### Torsion -/

/-- Let `ρ : R → S` be a homomorphism whose kernel consists of `g`-power torsion elements. If `D`
holds for the image of `ρ`, and modulo every ideal of `R` containing a power of `g`, then it holds
for `R`. -/
private theorem of_range_of_torsion {R S : Type u} [CommRing R] [Algebra A R] [CommRing S]
    [Algebra A S] (ρ : R →ₐ[A] S) {g : R} (hρ : ∀ n, ρ n = 0 → ∃ m : ℕ, g ^ m * n = 0)
    (hg : ∀ (m : ℕ) (I : Ideal R), g ^ m ∈ I → D (R ⧸ I)) (hD : D ρ.range) : D R := by
  by_contra hR
  obtain ⟨I, ⟨hIJ, hI⟩, hmax⟩ := h.exists_maximal_ideal hR (RingHom.ker (ρ : R →+* S))
  suffices RingHom.ker (ρ : R →+* S) ≤ I from hI <|
    le_antisymm hIJ this ▸ h.mono _ _ (Ideal.quotientKerEquivRange ρ).symm.toAlgHom hD
  intro n hn
  by_contra hnI
  obtain ⟨m, hm⟩ := hρ n hn
  refine hI (h.quotient_of_mul_mem (hm ▸ I.zero_mem) (hg m _ ?_) ?_)
  · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  · by_contra hD'
    refine hnI (hmax (y := I ⊔ Ideal.span {n}) ⟨sup_le hIJ ?_, hD'⟩ le_sup_left
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self n)))
    rwa [Ideal.span_singleton_le_iff_mem]

/-- Suppose that `D` holds for `A ⧸ I` whenever `I` is strictly larger than the kernel of
`A → K`. Then it holds for every algebra which kills this kernel and a power of an element outside
of it. -/
private theorem of_algebraMap_pow_eq_zero {K : Type u} [Field K] [Algebra A K]
    (hK : ∀ I : Ideal A, RingHom.ker (algebraMap A K) < I → D (A ⧸ I))
    {Q : Type u} [CommRing Q] [Algebra A Q]
    (hQ : RingHom.ker (algebraMap A K) ≤ RingHom.ker (algebraMap A Q))
    {g : A} (hg : algebraMap A K g ≠ 0) {m : ℕ} (hgm : algebraMap A Q g ^ m = 0) : D Q := by
  refine h.mono _ _ (Ideal.kerLiftAlg (Algebra.ofId A Q)) (hK _ (hQ.lt_of_not_ge fun hle ↦ ?_))
  have : g ^ m ∈ RingHom.ker (algebraMap A K) := hle (by rwa [RingHom.mem_ker, map_pow])
  rw [RingHom.mem_ker, map_pow] at this
  exact hg (eq_zero_of_pow_eq_zero this)

/-! ### Subalgebras of the residue field -/

omit h in
/-- If `R` is contained in `K`, every element of the kernel of a homomorphism from the chart
`g x = f` over `R` to `K` is killed by a power of `g`. -/
private theorem exists_pow_mul_eq_zero {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [FaithfulSMul R K] {f g : R} (π : AdjoinRoot (C g * X - C f) →ₐ[R] K)
    {n : AdjoinRoot (C g * X - C f)} (hn : π n = 0) :
    ∃ m : ℕ, algebraMap R (AdjoinRoot (C g * X - C f)) g ^ m * n = 0 := by
  obtain ⟨m, r, hr⟩ := AdjoinRoot.exists_of_pow_mul_eq_of_C_mul_X_sub_C n
  rw [← AdjoinRoot.algebraMap_eq] at hr
  have hr0 : algebraMap R K r = 0 := by rw [← π.commutes, ← hr, map_mul, hn, mul_zero]
  rw [(FaithfulSMul.algebraMap_eq_zero_iff R K).mp hr0, map_zero, map_pow] at hr
  exact ⟨m, hr⟩

/-- Let `R` be a maximal subalgebra of `K` for which `D` fails. If `D` fails on the chart `g x = f`
over `R` and `g z = f` in `K`, where `g ≠ 0`, then `z ∈ R`. -/
private theorem mem_of_not_adjoinRoot {K : Type u} [Field K] [Algebra A K]
    (hK : ∀ I : Ideal A, RingHom.ker (algebraMap A K) < I → D (A ⧸ I))
    {R : Subalgebra A K} (hR : Maximal (fun B : Subalgebra A K ↦ ¬ D B) R)
    {z : K} {f g : A} (hg : algebraMap A K g ≠ 0) (hz : algebraMap A K g * z = algebraMap A K f)
    (hD : ¬ D (AdjoinRoot (C (algebraMap A R g) * X - C (algebraMap A R f)))) : z ∈ R := by
  have hz' : (C (algebraMap A R g) * X - C (algebraMap A R f)).eval₂ (algebraMap R K) z = 0 := by
    simpa [sub_eq_zero, ← IsScalarTower.algebraMap_apply] using hz
  let π := AdjoinRoot.liftAlgHom _ (Algebra.ofId R K) z hz'
  have hrange : ¬ D (π.restrictScalars A).range := fun hq ↦ hD <| by
    refine h.of_range_of_torsion (π.restrictScalars A) (fun n hn ↦ exists_pow_mul_eq_zero π hn)
      (fun m I hm ↦ h.of_algebraMap_pow_eq_zero hK (fun a ha ↦ ?_) hg (m := m) ?_) hq
    · have h0 : algebraMap A R a = 0 := (FaithfulSMul.algebraMap_eq_zero_iff R K).mp <| by
        rwa [← IsScalarTower.algebraMap_apply]
      exact (IsScalarTower.algebraMap_apply A R _ a).trans ((congrArg _ h0).trans (map_zero _))
    · rwa [← Ideal.Quotient.eq_zero_iff_mem] at hm
  exact hR.2 hrange (fun r hr ↦ ⟨algebraMap R _ ⟨r, hr⟩, π.commutes ⟨r, hr⟩⟩)
    ⟨AdjoinRoot.root _, AdjoinRoot.liftAlgHom_root _ (Algebra.ofId R K) z hz'⟩

/-- A maximal subalgebra of a residue field `K` of `A` for which `D` fails contains `z` or `z⁻¹` for
each `z ∈ K`. -/
private theorem mem_or_inv_mem {P : Ideal A} [P.IsPrime] (hP : ∀ I : Ideal A, P < I → D (A ⧸ I))
    {R : Subalgebra A P.ResidueField}
    (hR : Maximal (fun B : Subalgebra A P.ResidueField ↦ ¬ D B) R) (z : P.ResidueField) :
    z ∈ R ∨ z⁻¹ ∈ R := by
  rw [← Ideal.ker_algebraMap_residueField P] at hP
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ P) z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hg := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := P.ResidueField) hb
  rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at hg
  simp only [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rcases eq_or_ne (algebraMap A P.ResidueField f) 0 with hf | hf
  · exact .inl (by simp [hf])
  by_cases hD : D (AdjoinRoot (C (algebraMap A R g) * X - C (algebraMap A R f)))
  · rw [inv_div]
    exact .inr <| h.mem_of_not_adjoinRoot hP hR hf (mul_div_cancel₀ _ hf)
      fun hD' ↦ hR.1 (h.chart R _ _ hD hD')
  · exact .inl <| h.mem_of_not_adjoinRoot hP hR hg (mul_div_cancel₀ _ hg) hD

/-- **Valuative induction.** A property of `A`-algebras which satisfies the conditions of
`TauCeti.ValuativePred`, in particular holds for the valuation rings over `A`, holds for `A`. -/
theorem holds : D A := by
  by_contra hA
  obtain ⟨P, hP⟩ := h.exists_maximal_ideal hA ⊤
  have := h.isPrime_of_maximal hP
  have hlt (I : Ideal A) (hI : P < I) : D (A ⧸ I) := by
    by_contra hD
    exact hI.not_ge (hP.2 ⟨le_top, hD⟩ hI.le)
  have h0 : ¬ D (IsScalarTower.toAlgHom A (A ⧸ P) P.ResidueField).range := fun hD ↦
    hP.1.2 (h.mono _ _ (AlgEquiv.ofInjective _
      P.injective_algebraMap_quotient_residueField).symm.toAlgHom hD)
  obtain ⟨R, hR⟩ := h.exists_maximal_subalgebra h0
  have : ValuationRing R := ValuationRing.iff_dvd_total.mpr ⟨fun a b ↦ ?_⟩
  · exact hR.1 (h.val R)
  rcases eq_or_ne (a : P.ResidueField) 0 with ha | ha
  · exact .inr (ZeroMemClass.coe_eq_zero.mp ha ▸ dvd_zero b)
  rcases eq_or_ne (b : P.ResidueField) 0 with hb | hb
  · exact .inl (ZeroMemClass.coe_eq_zero.mp hb ▸ dvd_zero a)
  rcases h.mem_or_inv_mem hlt hR (b / a) with hz | hz
  · exact .inl ⟨⟨_, hz⟩, Subtype.ext (mul_div_cancel₀ _ ha).symm⟩
  · rw [inv_div] at hz
    exact .inr ⟨⟨_, hz⟩, Subtype.ext (mul_div_cancel₀ _ hb).symm⟩

end ValuativePred

end TauCeti
