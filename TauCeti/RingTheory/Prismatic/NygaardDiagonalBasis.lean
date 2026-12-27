/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardWeightedFibre
import Mathlib.LinearAlgebra.LinearIndependent.Basic

-- Compute the residue algebra on coefficients.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# The diagonal basis calculation over a perfect prism

The Frobenius formula in the one-coordinate calculation of
Bhatt–Scholze, §12.2, involves a permutation of the indices and
individual unit factors. They are retained here. An ordinary basis
modulo `(p,d)` suffices for all the weighted presentation conditions.
-/

public noncomputable section

open Ideal
open scoped Pointwise

universe v

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {R A : Type v} {ι : Type*} [CommRing R] [CommRing A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  (f : Hom P Q) (d : P.Orientation)

local notation "φ" => DeltaRing.frobenius p R
local notation "ψ" => DeltaRing.frobenius p A
local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen (d.map f))))

attribute [local instance] weightResidueAlgebra

theorem weightResidue_smul (a : R) (x : A) :
    Ideal.Quotient.mk I a • Ideal.Quotient.mk J x = Ideal.Quotient.mk J (f a * x) := by
  rw [Algebra.smul_def, map_mul]
  change f.weightResidueMap d (Ideal.Quotient.mk I a) * _ = _
  rw [weightResidueMap, Ideal.quotientMap_mk]
  rfl

variable [Algebra R A] {e : R} {w : ι → ℕ} {u : ι → A} {ρ : ι ≃ ι} {c : ι → Rˣ}

/-- Generation after reduction modulo `(p,d)` implies generation modulo
`(p,e)` for a Frobenius preimage `e`. -/
theorem generate_of_residue (hf : f.toRingHom = algebraMap R A)
    (he : φ e = d.gen)
    (hgen : Submodule.span (R ⧸ I) (Set.range (fun a ↦ Ideal.Quotient.mk J (u a))) = ⊤) :
    (⊤ : Submodule R A) ≤ Submodule.span R (Set.range u) ⊔
      (e • (⊤ : Submodule R A) ⊔ (p : R) • (⊤ : Submodule R A)) := by
  intro x _
  let M := Submodule.span R (Set.range u)
  have h : ∀ y ∈ Submodule.span (R ⧸ I) (Set.range (fun a ↦ Ideal.Quotient.mk J (u a))),
      ∃ z ∈ M, Ideal.Quotient.mk J z = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨u a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩
    | zero => exact ⟨0, M.zero_mem, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := hy
      exact ⟨z + t, M.add_mem hz ht, map_add _ _ _⟩
    | smul a x _ hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨b • z, M.smul_mem b hz, ?_⟩
      rw [Algebra.smul_def, ← hf, f.weightResidue_smul d]
      rfl
  obtain ⟨z, hz, heq⟩ := h (Ideal.Quotient.mk J x) (by rw [hgen]; trivial)
  have he' : ψ (algebraMap R A e) = (d.map f).gen := by
    rw [← hf]
    exact (f.map_frobenius e).symm.trans (congrArg f he)
  have hle := (d.map f).le_sup_preimage he'
  rw [(d.map f).ideal_eq] at hle
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
    (hle (Ideal.Quotient.eq.mp heq.symm))
  obtain ⟨y, rfl⟩ := mem_span_singleton.mp ha
  obtain ⟨t, rfl⟩ := mem_span_singleton.mp hb
  refine Submodule.mem_sup.mpr ⟨z, hz, x - z, ?_, add_sub_cancel _ _⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨t, Submodule.mem_top, rfl⟩,
    _, ⟨y, Submodule.mem_top, rfl⟩, by
      change e • t + (p : R) • y = _
      rw [Algebra.smul_def, Algebra.smul_def, map_natCast, add_comm, hab]⟩

/-- The residue basis and Frobenius calculation for a weighted family. -/
structure DiagonalBasis (e : R) (w : ι → ℕ) (u : ι → A) (ρ : ι ≃ ι) (c : ι → Rˣ) : Prop where
  base : f.toRingHom = algebraMap R A
  preimage : φ e = d.gen
  independent : LinearIndependent (R ⧸ I) (fun a ↦ Ideal.Quotient.mk J (u a))
  span : Submodule.span (R ⧸ I) (Set.range (fun a ↦ Ideal.Quotient.mk J (u a))) = ⊤
  frobenius : ∀ a, ψ (u a) = (d.map f).gen ^ w a * (f (c a) * u (ρ a))

namespace DiagonalBasis

variable {f d} (h : f.DiagonalBasis d e w u ρ c)

include h in
theorem presentation :
    f.WeightPresentation d e w u (fun a ↦ f (c a) * u (ρ a)) := by
  refine ⟨h.base, h.preimage, fun a ↦ (h.frobenius a).symm, ?_,
    f.generate_of_residue d h.base h.preimage h.span⟩
  simp_rw [← f.weightResidue_smul d]
  exact (h.independent.comp ρ ρ.injective).units_smul
    (fun a ↦ Units.map (Ideal.Quotient.mk I).toMonoidHom (c a))

include h in
theorem span_divided : Submodule.span (R ⧸ I)
    (Set.range (fun a ↦ Ideal.Quotient.mk J (f (c a) * u (ρ a)))) = ⊤ := by
  apply top_unique
  rw [← h.span, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨a, rfl⟩ := ρ.surjective i
  have hm := Submodule.smul_mem (Submodule.span (R ⧸ I)
    (Set.range (fun a ↦ Ideal.Quotient.mk J (f (c a) * u (ρ a)))))
    (Ideal.Quotient.mk I (↑(c a)⁻¹ : R)) (Submodule.subset_span ⟨a, rfl⟩)
  rw [f.weightResidue_smul d, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hm
  exact hm

include h in
theorem flatDividedFibre (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal) :
    let g := f.weightFibreMap d hR (e := e) h.preimage
    (d.map f).FlatDividedFibre
      (Ideal.Quotient.mk (Ideal.span {(p : A)} ⊔ Ideal.span {f e})) g := by
  exact h.presentation.flatDividedFibre hR ht h.span_divided

variable (hR : DeltaRing.IsPerfect p R)

omit [Algebra R A] in
include hR in
private theorem smul_quotient_mem
    (W : Submodule A (twist ψ (A ⧸ Ideal.span {(d.map f).gen})))
    (a : R) (x : A) (hx : Ideal.Quotient.mk (Ideal.span {(d.map f).gen}) x ∈ W) :
    Ideal.Quotient.mk (Ideal.span {(d.map f).gen}) (f a * x) ∈ W := by
  obtain ⟨b, rfl⟩ := hR.bijective.surjective a
  rw [map_mul, f.map_frobenius]
  exact W.smul_mem (f b) hx

omit [Algebra R A] in
include hR in
theorem weightSpan_units (n : ℕ) :
    weightSpan ψ (d.map f).gen w (fun a ↦ f (c a) * u (ρ a)) n =
      weightSpan ψ (d.map f).gen w (fun a ↦ u (ρ a)) n := by
  rw [weightSpan, weightSpan]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact smul_quotient_mem hR _ _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have hm := smul_quotient_mem (f := f) (d := d) hR
      (weightSpan ψ (d.map f).gen w (fun a ↦ f (c a) * u (ρ a)) n)
      (↑(c a)⁻¹ : R) (f (c a) * u (ρ a)) (Submodule.subset_span ⟨a, rfl⟩)
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hm
    exact hm

include h hR in
/-- The units in the diagonal formula affect individual values and
cancel from the description of the closed spans. -/
theorem good (ht : Q.IsTransversal) :
    GoodForSteps (d.map f).isRegular (fil ψ Q.ideal)
      (fun i ↦ ⨅ n : ℕ, weightSpan ψ (d.map f).gen w (fun a ↦ u (ρ a)) i ⊔
        (p : A) ^ n • (⊤ : Submodule A (twist ψ (A ⧸ Ideal.span {(d.map f).gen})))) := by
  have h' := h.presentation.good hR ht
  simp_rw [weightSpan_units hR] at h'
  exact h'

end DiagonalBasis

end TauCeti.Prism.Hom
