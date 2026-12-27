/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGradeLimit

/-!
# The divided image as a closed weighted span

The image of the actual Nygaard grade is computed by closing the span
of the divided values up to the given weight. The span uses the twisted
scalar action. This calculation does not assume a conjugate filtration.
-/

public noncomputable section

open Ideal
open scoped Pointwise

namespace TauCeti.Prismatic.Nygaard

variable {D R ι : Type*} [CommRing D] [CommRing R] [Algebra R D]
  {θ : D →+* D} {r d : D} (hd : IsRegular d)

local notation "N" => fil θ (span (singleton d))
local notation "G" => gr θ (span (singleton d))
local notation "V" => twist θ (D ⧸ span (singleton d))
local notation "L" => gradeToTwist θ hd

/-- Residue generators on the ideals give residue generators of the
actual grades. -/
theorem span_grade (i : ℕ) (x : ι → N i)
    (hs : SpansStep R (filtration θ (span {d})) r i (fun j ↦ (x j).val)) :
    (⊤ : Submodule D (G i)) ≤
      Submodule.span D (Set.range (fun j ↦ (Submodule.Quotient.mk (x j) : G i))) ⊔
        r • (⊤ : Submodule D (G i)) := by
  rw [SpansStep, filtration_ideal] at hs
  let P := Submodule.span D (Set.range (fun j ↦ (Submodule.Quotient.mk (x j) : G i)))
  let q := (Submodule.comap (N i).subtype (N (i + 1))).mkQ
  have hspan : Submodule.span R (Set.range (fun j ↦ (x j).val)) ≤
      ((P.comap q).map (N i).subtype).restrictScalars R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨x j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  intro z _
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp (hs u.property)
  obtain ⟨v, hv, rfl⟩ := hspan ha
  obtain ⟨c, hc, t, ht, rfl⟩ := (mem_stepError_iff _ _).mp hb
  let y : N i := ⟨t, ht⟩
  refine Submodule.mem_sup.mpr ⟨q v, hv, r • q y, ⟨q y, Submodule.mem_top, rfl⟩, ?_⟩
  change q v + r • q y = q u
  rw [← map_smul, ← map_add]
  symm
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change u.val - (v.val + r * t) ∈ N (i + 1)
  change v.val + (c + r * t) = u.val at he
  rwa [← he, add_sub_add_left_eq_sub, add_sub_cancel_right]

theorem span_pow_of_span {X : Type*} [AddCommGroup X] [Module D X] {P : Submodule D X}
    (h : ⊤ ≤ P ⊔ r • (⊤ : Submodule D X)) (n : ℕ) :
    ⊤ ≤ P ⊔ r ^ n • (⊤ : Submodule D X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    obtain ⟨a, ha, _, ⟨y, _, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (ih hx)
    obtain ⟨b, hb, _, ⟨z, _, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (h (Submodule.mem_top (x := y)))
    change a + r ^ n • (b + r • z) ∈ _
    rw [smul_add, ← mul_smul, ← pow_succ, ← add_assoc]
    exact Submodule.mem_sup.mpr ⟨_, P.add_mem ha (P.smul_mem _ hb), _,
      ⟨z, Submodule.mem_top, rfl⟩, rfl⟩

/-- The generators are representatives of the divided values themselves. -/
@[expose] def weightSpan (θ : D →+* D) (d : D) (w : ι → ℕ) (U : ι → D) (n : ℕ) :
    Submodule D (twist θ (D ⧸ span {d})) :=
  Submodule.span D (Set.range (fun a : {a // w a ≤ n} ↦
    (show twist θ (D ⧸ span {d}) from Ideal.Quotient.mk (span {d}) (U a))))

variable {e : R} (he : θ (algebraMap R D e) = d)
  (w : ι → ℕ) (u U : ι → D) (hU : ∀ a, d ^ w a * U a = θ (u a))

include he hU in
theorem weighted_fil_mem (n : ℕ) (a : {a // w a ≤ n}) :
    weighted e w u n a ∈ N n := by
  rw [mem_fil_span_singleton_iff]
  refine ⟨U a, ?_⟩
  rw [weighted, Algebra.smul_def, map_mul, map_pow, map_pow, he, ← hU, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel a.property]

include he hU in
theorem grade_weighted (n : ℕ) (a : {a // w a ≤ n}) :
    L n (Submodule.Quotient.mk (⟨_, weighted_fil_mem he w u U hU n a⟩ : N n)) =
      (show V from Ideal.Quotient.mk (span {d}) (U a)) := by
  change grDividedFrobenius θ hd n (Submodule.Quotient.mk
    (⟨_, weighted_fil_mem he w u U hU n a⟩ : N n)) = Ideal.Quotient.mk _ _
  rw [grDividedFrobenius_mk]
  apply congrArg (Submodule.Quotient.mk (p := span {d}))
  apply (dividedFrobenius_eq_iff hd).mpr
  change d ^ n * U a = θ (weighted e w u n a)
  rw [weighted, Algebra.smul_def, map_mul, map_pow, map_pow, he, ← hU, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel a.property]

include he hU in
theorem weightSpan_le (n : ℕ) : weightSpan θ d w U n ≤ (L n).hom.range := by
  rw [weightSpan, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact ⟨_, grade_weighted hd he w u U hU n a⟩

include he hU in
theorem range_le_weightSpan_sup (i n : ℕ)
    (hs : SpansStep R (filtration θ (span {d})) r i (weighted e w u i)) :
    (L i).hom.range ≤ weightSpan θ d w U i ⊔ r ^ n • (⊤ : Submodule D (V)) := by
  let x (a : {a // w a ≤ i}) : N i := ⟨_, weighted_fil_mem he w u U hU i a⟩
  have hl := span_pow_of_span (span_grade i x hs) n
  have hsub : Submodule.span D (Set.range (fun a ↦ (Submodule.Quotient.mk (x a) : G i))) ≤
      (weightSpan θ d w U i).comap (L i).hom := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, (grade_weighted hd he w u U hU i a).symm⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, ha, _, ⟨z, _, rfl⟩, hy⟩ := Submodule.mem_sup.mp (hl (Submodule.mem_top (x := y)))
  change a + r ^ n • z = y at hy
  rw [← hy, map_add, map_smul]
  exact Submodule.mem_sup.mpr ⟨_, hsub ha, _, ⟨_, Submodule.mem_top, rfl⟩, rfl⟩

variable (hr : θ r = r) (ht : ∀ x : D, d ∣ r * x → d ∣ x)
  (M : ℕ → Ideal D) (hM : ∀ i, M i ≤ fil θ (span {d}) i)
  (hK : ModKernel θ r hd M hM) (ha : Antitone M)
  (hθ : span {r} ⊔ span {d} ≤ (span {r} ⊔ span {d}).comap θ)
  (hD : IsDerivedComplete (span {r}) D) (hzero : M 0 = ⊤)

include hr in
theorem reduceMod_smul_pow (n : ℕ) (x : V) :
    reduceMod r d n (show D ⧸ span {d} from r ^ n • x) = 0 := by
  change reduceMod r d n (Ideal.Quotient.mk _ (θ (r ^ n)) * (show D ⧸ span {d} from x)) = 0
  rw [map_pow, hr, map_mul]
  apply mul_eq_zero_of_left
  change Ideal.Quotient.mk (span {r} ^ n ⊔ span {d}) (r ^ n) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Submodule.mem_sup_left (Ideal.pow_mem_pow (mem_span_singleton_self r) n))

include hr ht hM hK ha hθ hD hzero he hU in
/-- The closed span description in the twisted reduction. -/
theorem ModKernel.range_eq_closed_weightSpan (i : ℕ)
    (hs : SpansStep R (filtration θ (span {d})) r i (weighted e w u i)) :
    (L i).hom.range = ⨅ n : ℕ, weightSpan θ d w U i ⊔ r ^ n • (⊤ : Submodule D (V)) := by
  refine le_antisymm (le_iInf fun n ↦ range_le_weightSpan_sup hd he w u U hU i n hs) ?_
  intro x hx
  apply (ModKernel.mem_range_iff_reduceMod hd hr ht M hM hK ha hθ hD hzero i x).mpr
  intro n
  obtain ⟨a, ha', _, ⟨z, _, rfl⟩, he'⟩ := Submodule.mem_sup.mp
    ((Submodule.mem_iInf _).mp hx n)
  obtain ⟨t, rfl⟩ := weightSpan_le hd he w u U hU i ha'
  refine ⟨t, ?_⟩
  rw [← he']
  change reduceMod r d n (grDividedFrobenius θ hd i t) =
    reduceMod r d n (grDividedFrobenius θ hd i t + (show D ⧸ span {d} from r ^ n • z))
  rw [map_add, reduceMod_smul_pow hr, add_zero]

end TauCeti.Prismatic.Nygaard
