/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierDistinguished

/-!
# Testing a Cartier–Witt divisor on perfect field points

For a map to the Witt vectors the two coordinate conditions amount to
the image generating precisely (p) over each perfect field point. This
part of Bhatt, *Prismatic F-gauges*, Proposition 5.1.2 works even before
assuming that the source is an invertible module.
-/

public section

universe u

namespace TauCeti.Prismatic.WCart

open Ideal WittVector

variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime]
  {I : Type*} [AddCommGroup I] [Module (WittVector p R) I]

/-- The coordinate predicate for a Cartier–Witt divisor on a line. The predicate
also makes sense for arbitrary source modules. -/
structure IsCartierWitt (α : I →ₗ[WittVector p R] WittVector p R) : Prop where
  nilpotent_p : IsNilpotent (p : R)
  nilpotent : ∀ i, IsNilpotent ((α i).coeff 0)
  generates : span (Set.range fun i ↦ (α i).coeff 1) = ⊤

theorem image_eq_span_p_iff {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    {ι : Type*} (x : ι → WittVector p K) :
    span (Set.range x) = span {(p : WittVector p K)} ↔
      (∀ i, (x i).coeff 0 = 0) ∧ (∃ i, (x i).coeff 1 ≠ 0) := by
  have h0 : span (Set.range x) ≤ span {(p : WittVector p K)} ↔
      ∀ i, (x i).coeff 0 = 0 := by
    rw [← WittVector.ker_constantCoeff, span_le, Set.range_subset_iff]
    exact Iff.rfl
  constructor
  · intro he
    have hx := h0.mp he.le
    refine ⟨hx, ?_⟩
    by_contra! hall
    have hle : span (Set.range x) ≤ span {(p : WittVector p K) ^ 2} := by
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine (mem_span_p_pow_iff_le_coeff_eq_zero _ _).mpr ?_
      rintro (_ | _ | m) hm
      · exact hx i
      · exact hall i
      · exact (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) hm).elim
    rw [he, span_singleton_le_iff_mem, mem_span_singleton, sq] at hle
    obtain ⟨a, ha⟩ := hle
    rw [mul_assoc] at ha
    have hp0 := (WittVector.irreducible (p := p) (k := K)).ne_zero
    have hu : IsUnit (p : WittVector p K) := IsUnit.of_mul_eq_one a
      (mul_left_cancel₀ hp0 (ha.symm.trans (mul_one _).symm))
    exact (WittVector.irreducible (p := p) (k := K)).not_isUnit hu
  · rintro ⟨hx, i, hi⟩
    have hd : IsDistinguishedWitt (x i) :=
      ⟨isNilpotent_iff_eq_zero.mpr (hx i), isUnit_iff_ne_zero.mpr hi⟩
    refine le_antisymm (h0.mpr hx) ?_
    rw [span_singleton_le_iff_mem]
    exact Ideal.mem_of_dvd _ (isDistinguishedWitt_iff_associated.mp hd).symm.dvd
      (subset_span (Set.mem_range_self i))

/-- The perfect field test in arbitrary target universe. -/
theorem IsCartierWitt.image_eq_span_p {α : I →ₗ[WittVector p R] WittVector p R}
    (hx : IsCartierWitt α) {K : Type*} [Field K] [CharP K p] [PerfectRing K p] (f : R →+* K) :
    span (Set.range (fun i ↦ WittVector.map f (α i))) = span {(p : WittVector p K)} := by
  refine (image_eq_span_p_iff _).mpr
    ⟨fun i ↦ isNilpotent_iff_eq_zero.mp ((hx.nilpotent i).map f), ?_⟩
  by_contra! he
  have hle : span (Set.range fun i ↦ (α i).coeff 1) ≤ RingHom.ker f :=
    span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he i)
  exact one_ne_zero (α := K) ((map_one f).symm.trans
    (show f 1 = 0 from hle (hx.generates.symm ▸ Submodule.mem_top)))

/-- The image of the map after extending scalars to the Witt vectors of every
perfect field point generates the ideal (p). -/
theorem isCartierWitt_iff_perfect_points (h : IsNilpotent (p : R))
    (α : I →ₗ[WittVector p R] WittVector p R) :
    IsCartierWitt α ↔ ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p] (f : R →+* K),
      span (Set.range (fun i ↦ WittVector.map f (α i))) = span {(p : WittVector p K)} := by
  constructor
  · exact fun hx _ _ _ _ f ↦ hx.image_eq_span_p f
  · intro hx
    refine ⟨h, fun i ↦ (nilpotent_iff_perfect_points h).mpr ?_,
      (span_range_eq_top_iff_perfect_points h _).mpr ?_⟩
    · exact fun K _ _ _ f ↦ ((image_eq_span_p_iff _).mp (hx K f)).1 i
    · exact fun K _ _ _ f ↦ ((image_eq_span_p_iff _).mp (hx K f)).2

/-- The test in terms of the extension of the image ideal. -/
theorem IsCartierWitt.map_range {α : I →ₗ[WittVector p R] WittVector p R}
    (hx : IsCartierWitt α) {K : Type*} [Field K] [CharP K p] [PerfectRing K p] (f : R →+* K) :
    Ideal.map (WittVector.map f) (LinearMap.range α) = span {(p : WittVector p K)} := by
  change span (WittVector.map f '' Set.range α) = _
  rw [← Set.range_comp]
  exact hx.image_eq_span_p f

/-- On a trivial line the vector representing the section must be distinguished. -/
theorem isCartierWitt_ofElement_iff (h : IsNilpotent (p : R)) (x : WittVector p R) :
    IsCartierWitt (LinearMap.mulLeft (WittVector p R) x) ↔ IsDistinguishedWitt x := by
  rw [isCartierWitt_iff_perfect_points h, isDistinguishedWitt_iff_perfect_points h]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun f ↦ ?_
  have he : span (Set.range (fun i ↦ WittVector.map f
      (LinearMap.mulLeft (WittVector p R) x i))) = span {WittVector.map f x} := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      change WittVector.map f (x * i) ∈ span {WittVector.map f x}
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [span_singleton_le_iff_mem]
      exact subset_span ⟨1, congrArg (WittVector.map f) (mul_one x)⟩
  rw [he, eq_comm, Ideal.span_singleton_eq_span_singleton]

end TauCeti.Prismatic.WCart
