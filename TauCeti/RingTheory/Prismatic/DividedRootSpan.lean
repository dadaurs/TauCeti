/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.DividedRootSymbols

/-!
# Finite degree comparison for translated q-divided powers

Suppose the orientation admits a Frobenius preimage `e`. In grade `n` we may
then represent the divided powers of degrees `i ≤ n` by `e^(n-i) b_i`.
Their span maps onto exactly the corresponding finite step of the divided
power image in the reduction. The comparison exhausts the Nygaard grade
if and only if these finitely many translated classes generate it.
-/

public noncomputable section

namespace TauCeti.DeltaRing.RootDatum

open QCrys Ideal Prismatic.Nygaard DividedPowerAlgebra

variable {p : ℕ} [hp : Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D] {q : D}
  (t : RootDatum p D) (hd : t.d = qInteger q p) (hq : delta p q = 0)
  (hc : t.c = 0) (hr : IsRegular t.d) {e : D} (he : frobenius p D e = t.d)

local notation "φ" => frobenius p D
local notation "J" => span {(t.d : D)}
local notation "π" => Ideal.Quotient.mk J
local notation "b" => t.qDividedPower q
local notation "G" => grDividedFrobenius φ hr

include hd hq hc he in
/-- Multiplication by a power of the chosen preimage raises the degree to `n`. -/
theorem pow_mul_qDividedPower_mem_fil {i n : ℕ} (hi : i ≤ n) :
    e ^ (n - i) * b i ∈ fil φ J n := by
  rw [mem_fil_span_singleton_iff, map_mul, map_pow, he,
    t.frobenius_qDividedPower hd (frobenius_apply_of_delta_eq_zero hq) hc, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel hi]
  exact dvd_mul_right _ _

/-- The `n+1` candidate generators of the `n`-th Nygaard grade. -/
def translatedSymbol (n : ℕ) (i : Fin (n + 1)) : gr φ J n :=
  Submodule.Quotient.mk
    (⟨e ^ (n - i.val) * b i, t.pow_mul_qDividedPower_mem_fil hd hq hc he
      (Nat.le_of_lt_succ i.isLt)⟩ : fil φ J n)

local notation "z" => t.translatedSymbol hd hq hc he

/-- Translation by `e` leaves the divided Frobenius image unchanged. -/
theorem grDividedFrobenius_translatedSymbol (n : ℕ) (i : Fin (n + 1)) :
    G n (z n i) = G i (t.qSymbol hd (frobenius_apply_of_delta_eq_zero hq) hc i) := by
  rw [translatedSymbol, grDividedFrobenius_mk, Ideal.Quotient.mk_eq_mk,
    grDividedFrobenius_qSymbol]
  apply congrArg π
  rw [dividedFrobenius_eq_iff, map_mul, map_pow, he,
    t.frobenius_qDividedPower hd (frobenius_apply_of_delta_eq_zero hq) hc,
    ← mul_assoc (t.d ^ (n - i.val)), ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

variable (R : Type*) [CommRing R]

local notation "H" => t.qSymbolHom hd hq hc hr R
local notation "W" => fun n : ℕ ↦ Submodule.span R
  (Set.range fun i : Fin (n + 1) ↦ H (dp R i (1 : R)))

/-- The translated classes map onto the finite divided power span, even
when there are relations among those divided powers in the reduction. -/
theorem image_span_translatedSymbol [Algebra R (D ⧸ J)]
    (hR : Set.range (algebraMap R (D ⧸ J)) = Set.range ((π).comp φ)) (n : ℕ) :
    G n '' (Submodule.span D (Set.range (z n)) : Set (gr φ J n)) = ((W) n : Set (D ⧸ J)) := by
  have hb (i : Fin (n + 1)) : G n (z n i) = H (dp R i (1 : R)) := by
    rw [grDividedFrobenius_translatedSymbol, qSymbolHom_dp]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change G n x ∈ (W) n
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, (hb i).symm⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have h : π (φ a) ∈ Set.range (algebraMap R (D ⧸ J)) := by
        rw [hR]
        exact ⟨a, rfl⟩
      obtain ⟨r, hr⟩ := h
      rw [map_smulₛₗ, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← hr, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hx
  · intro x hx
    change x ∈ (W) n at hx
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨z n i, Submodule.subset_span (Set.mem_range_self i), hb i⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b', hb', rfl⟩ := hy
      exact ⟨a + b', add_mem ha hb', map_add _ _ _⟩
    | smul r _ _ hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      have h : algebraMap R (D ⧸ J) r ∈ Set.range ((π).comp φ) := by
        rw [← hR]
        exact Set.mem_range_self _
      obtain ⟨a, ha⟩ := h
      refine ⟨a • x, Submodule.smul_mem _ _ hx, ?_⟩
      rw [map_smulₛₗ, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Algebra.smul_def, ← ha]
      rfl

/-- The finite divided power image fills the entire Nygaard image exactly
when the translated symbols generate the grade. -/
theorem range_grDividedFrobenius_eq_span_iff [Algebra R (D ⧸ J)]
    (hR : Set.range (algebraMap R (D ⧸ J)) = Set.range ((π).comp φ)) (n : ℕ) :
    Set.range (G n) = ((W) n : Set (D ⧸ J)) ↔
      Submodule.span D (Set.range (z n)) = ⊤ := by
  rw [← t.image_span_translatedSymbol hd hq hc hr he R hR]
  constructor
  · intro h
    apply top_unique
    intro x _
    have hmem : G n x ∈ Set.range (G n) := Set.mem_range_self _
    rw [h] at hmem
    obtain ⟨y, hy, he⟩ := hmem
    rwa [← grDividedFrobenius_injective φ hr n he]
  · intro h
    rw [h, Submodule.top_coe, Set.image_univ]

end TauCeti.DeltaRing.RootDatum
