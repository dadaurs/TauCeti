/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardQuantumCompletionModel
public import TauCeti.RingTheory.Prismatic.NygaardGradeFibre
public import TauCeti.RingTheory.Prismatic.NygaardIntegralStep

-- Use the canonical residue algebra and the lifted coefficient module.
import all TauCeti.RingTheory.Prismatic.NygaardWeightPresentation

/-!
# Flat residue grades of the divided-power steps

A weighted presentation with a basis of divided values supplies
flat grades over the special fibre of the base. In the coordinate
case each step on the special fibre is also the reduction of the
corresponding polynomial step before completion.
-/

public noncomputable section

open Ideal

universe v

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard Prismatic.Nygaard.Coordinate

variable {p : ℕ} [Fact p.Prime] {R A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [DeltaRing p R] [DeltaRing p A] {P : Prism p R} {Q : Prism p A}
  {f : Hom P Q} {d : P.Orientation} (hR : DeltaRing.IsPerfect p R) (ht : Q.IsTransversal)

local notation "δ" => d.map f
local notation "ψ" => DeltaRing.frobenius p A
local notation "I" => (span (singleton (p : R)) ⊔ P.ideal)
local notation "J" => (span (singleton (p : A)) ⊔ span (singleton (Orientation.gen δ)))
local notation "L" => (A ⧸ span (singleton (Orientation.gen δ)))
local notation "F" => Ideal.Quotient.factor (le_sup_right :
  span (singleton (Orientation.gen δ)) ≤ J)

attribute [local instance] weightResidueAlgebra stepAlgebra

namespace WeightPresentation

variable {ι : Type*} {e : R} {w : ι → ℕ} {u U : ι → A}
  (a : f.WeightPresentation d e w u U)
  (hs : Submodule.span (R ⧸ (span {(p : R)} ⊔ P.ideal))
    (Set.range (fun i ↦ Ideal.Quotient.mk (span {(p : A)} ⊔ span {(d.map f).gen}) (U i))) = ⊤)

/-- The residue filtration by low weights is exhaustive and has flat
successive quotients, with no transversality hypothesis on the base. -/
def residueGrades : f.ResidueGrades d (δ).dividedImage := by
  let v (i : ι) := Ideal.Quotient.mk J (U i)
  let W (n : ℕ) := Submodule.span (R ⧸ I) (v '' {i | w i ≤ n})
  have hm : Monotone W := fun _ _ h ↦ Submodule.span_mono
    (Set.image_mono (fun _ hi ↦ le_trans hi h))
  have hex (x : A ⧸ J) : ∃ n, x ∈ W n := by
    have hx : x ∈ Submodule.span (R ⧸ I) (Set.range v) := hs.ge Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨w i, Submodule.subset_span ⟨i, show w i ≤ w i from le_rfl, rfl⟩⟩
    | zero => exact ⟨0, (W 0).zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm'⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨max m n, Submodule.add_mem _ (hm (le_max_left _ _) hm') (hm (le_max_right _ _) hn)⟩
    | smul c y _ hy =>
      obtain ⟨n, hn⟩ := hy
      exact ⟨n, (W n).smul_mem c hn⟩
  refine ⟨WeightPresentation.regular_cokernel hR d ht a, W, ?_, hm, hex,
    flat_span_image a.independent _, ?_⟩
  · intro n y
    exact Set.ext_iff.mp (a.residue hR ht n).symm y
  · intro n
    have hf (m : ℕ) : Module.Flat (R ⧸ I) ((A ⧸ J) ⧸ W m) :=
      flat_quotient_span_image a.independent hs _
    have := hf n
    have := hf (n + 1)
    exact flat_grade_of_flat_cokernels (hm n.le_succ)

end WeightPresentation

namespace QuantumBasis

variable {q : R} {Y : Perfection A p} {u : exponents p → A}
  (b : f.QuantumBasis d q Y u) {x : A} (hx : Y.val 0 ^ p = (d.map f).gen * x)

local notation "K" => (R ⧸ span (singleton d.gen))
local notation "T" => AddMonoidAlgebra K (exponents p)
local notation "X" => span (singleton (variableOne p K))
local notation "α" => quotientRebase d.ideal_eq (T ⧸ X)
local notation "E" => b.polynomialExhaustion hR ht hx

/-- The intrinsic filtration by integral divided powers meets all the
residue-grade tests for completed base change. -/
def integralResidueGrades : f.ResidueGrades d (integralStep ψ (δ).gen x) := by
  have he : (δ).dividedImage = integralStep ψ (δ).gen x :=
    funext fun n ↦ (b.dividedImage_eq_coordinateStep hR ht hx n).trans
      (b.coordinateStep_eq_integralStep hR ht hx n)
  rw [← he]
  let a := (b.diagonal hR ht).choose_spec.choose_spec
  exact a.presentation.residueGrades hR ht a.span_divided

theorem integralResidueGrades_mem (n : ℕ) (y : A ⧸ J) :
    letI := α
    y ∈ (b.integralResidueGrades hR ht hx).step n ↔
      ∃ z ∈ ((E).step n).map (E).map, F z = y := by
  let := α
  rw [ResidueGrades.image, ← b.coordinateStep_eq_integralStep hR ht hx,
    ← b.dividedImage_eq_coordinateStep hR ht hx]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨v, hv, h⟩ := b.polynomialExhaustion_approx hR ht hx n 1 z hz
    rw [pow_one] at h
    have hh : F ((show L from z) - v) = 0 := (factor_zero_iff p _).mpr h
    rw [map_sub, sub_eq_zero] at hh
    exact ⟨v, hv, hh.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, b.polynomialExhaustion_le hR ht hx n z hz, rfl⟩

end QuantumBasis

end TauCeti.Prism.Hom
