/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardConvolution
public import TauCeti.RingTheory.Prismatic.NygaardBoundedClosure

/-!
# Closed convolution and its finite divided images

For the tensor product argument of Bhatt–Scholze, Proposition 12.8, work
along a ring map from the algebraic tensor product to a target such as
its prismatic completion. We close the extended convolution ideals in
the two-generator topology. Bounded torsion on the reduction suffices
to compute the divided image modulo every power of the other generator.
-/

public noncomputable section

open Ideal TensorProduct CategoryTheory

namespace TauCeti.Prismatic.Nygaard

variable {R A B D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
  [Algebra R A] [Algebra R B]
  (g : A ⊗[R] B →+* D) {φ : A →+* A} {ψ : B →+* B} {θ : D →+* D}
  {a : A} {b : B} {r d : D} {k : ℕ}

local notation "M" => AlgFiltration.ideal (convolution R φ ψ a b)
local notation "I" => (span (singleton r) ⊔ span (singleton d))

/-- Close the extended total-degree tensor ideal in the target. -/
@[expose]
def closedConvolution (φ : A →+* A) (ψ : B →+* B) (a : A) (b : B)
    (r d : D) (i : ℕ) : Ideal D :=
  ⨅ n : ℕ, ((convolution R φ ψ a b).ideal i).map g ⊔
    (span {r} ⊔ span {d}) ^ n

local notation "L" => closedConvolution g φ ψ a b r d

theorem closedConvolution_zero : L 0 = ⊤ := by
  simp [closedConvolution, Ideal.map_top]

theorem closedConvolution_antitone : Antitone (L) := by
  intro i j hij
  exact iInf_mono fun _ ↦ sup_le_sup_right (Ideal.map_mono
    ((convolution R φ ψ a b).antitone hij)) _

theorem map_le_closedConvolution (i : ℕ) : (M i).map g ≤ L i :=
  le_iInf fun _ ↦ le_sup_left

variable (hg : ∀ x y, θ (g (x ⊗ₜ[R] y)) = g (φ x ⊗ₜ[R] ψ y))
  (ha : g (a ⊗ₜ[R] (1 : B)) = d) (hb : g ((1 : A) ⊗ₜ[R] b) = d)
  (hd : IsRegular d) (ht : ∀ (m : ℕ) (x : D), d ∣ r ^ m * x → d ∣ r ^ k * x)
  (hθ : span {r} ⊔ span {d} ≤ (span {r} ⊔ span {d}).comap θ) (hD : IsDerivedComplete (span {r}) D)

include hg ha hb in
private theorem pow_mul_map_tmul {i j : ℕ} {x u : A} {y v : B}
    (hx : a ^ i * u = φ x) (hy : b ^ j * v = ψ y) :
    d ^ (i + j) * g (u ⊗ₜ[R] v) = θ (g (x ⊗ₜ[R] y)) := by
  rw [hg, ← hx, ← hy, pow_add, ← congrArg (· ^ i) ha, ← congrArg (· ^ j) hb,
    ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

include hg ha hb in
theorem map_convolution_le_fil (i : ℕ) : (M i).map g ≤ fil θ (span {d}) i := by
  rw [Ideal.map_le_iff_le_comap, tensorProduct_le_iff]
  intro l j h x hx y hy
  subst i
  rw [filtration_ideal] at hx hy
  obtain ⟨u, hu⟩ := mem_fil_span_singleton_iff.mp hx
  obtain ⟨v, hv⟩ := mem_fil_span_singleton_iff.mp hy
  exact mem_fil_span_singleton_iff.mpr
    ⟨_, (pow_mul_map_tmul g hg ha hb hu.symm hv.symm).symm⟩

include hg ha hb hd ht hθ hD in
/-- Closure preserves Nygaard divisibility in the bounded case. -/
theorem closedConvolution_le_fil (i : ℕ) : L i ≤ fil θ (span {d}) i := by
  rw [← iInf_fil_sup_pow hd ht hθ hD i]
  exact iInf_mono fun _ ↦ sup_le_sup_right (map_convolution_le_fil g hg ha hb i) _

variable (hA : IsRegular a) (hB : IsRegular b)

local notation "J" n => (span (singleton r) ^ n ⊔ span (singleton d))

/-- Divided pure tensors, reduced modulo the orientation and a power of
the other generator. -/
def reducedGenerators (θ : D →+* D) (r d : D) (φ : A →+* A) (ψ : B →+* B)
    (hA : IsRegular a) (hB : IsRegular b) (i n : ℕ) :
    Set (twist θ (D ⧸ (span {r} ^ n ⊔ span {d}))) :=
  {z | ∃ l j, l + j = i ∧ ∃ (x : fil φ (span {a}) l) (y : fil ψ (span {b}) j),
    Ideal.Quotient.mk (span {r} ^ n ⊔ span {d})
      (g (dividedFrobenius φ hA l x ⊗ₜ[R] dividedFrobenius ψ hB j y)) =
        (show D ⧸ (span {r} ^ n ⊔ span {d}) from z)}

local notation "U" i "," n => Submodule.span D (reducedGenerators g θ r d φ ψ hA hB i n)

/-- The divided map at precision `n`, with twisted scalars. -/
abbrev reducedDivided (θ : D →+* D) (r : D) (hd : IsRegular d) (i n : ℕ) :=
  (dividedToTwist θ hd i ≫ (ModuleCat.restrictScalars θ).map
    (ModuleCat.ofHom (span {r} ^ n ⊔ span {d}).mkQ)).hom

include hg ha hb in
private theorem reducedDivided_map_tmul {l j n : ℕ}
    (x : fil φ (span {a}) l) (y : fil ψ (span {b}) j)
    (h : g ((x : A) ⊗ₜ[R] (y : B)) ∈ fil θ (span {d}) (l + j)) :
    reducedDivided θ r hd (l + j) n ⟨_, h⟩ =
      (show twist θ (D ⧸ J n) from Ideal.Quotient.mk (J n)
        (g (dividedFrobenius φ hA l x ⊗ₜ[R] dividedFrobenius ψ hB j y))) := by
  apply congrArg (Ideal.Quotient.mk (J n)) (a₁ := dividedFrobenius θ hd _ ⟨_, h⟩)
  exact (dividedFrobenius_eq_iff hd).mpr (pow_mul_map_tmul g hg ha hb
    (pow_mul_dividedFrobenius hA x) (pow_mul_dividedFrobenius hB y))

include hg ha hb in
private theorem map_convolution_le_comap (i n : ℕ) :
    (M i).map g ≤ ((U i,n).comap (reducedDivided θ r hd i n)).map
      (fil θ (span {d}) i).subtype := by
  rw [Ideal.map_le_iff_le_comap, tensorProduct_le_iff]
  intro l j hij x hx y hy
  subst i
  have hm : x ⊗ₜ[R] y ∈ M (l + j) := (filtration φ (span {a})).tmul_mem_tensorProduct_ideal R
    (filtration ψ (span {b})) (a := l) (b := j) le_rfl hx hy
  have ht' := map_convolution_le_fil g hg ha hb _ (Ideal.mem_map_of_mem g hm)
  refine ⟨⟨_, ht'⟩, ?_, rfl⟩
  change reducedDivided θ r hd (l + j) n ⟨_, ht'⟩ ∈ U (l + j),n
  rw [filtration_ideal] at hx hy
  refine Submodule.subset_span ⟨l, j, rfl, ⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
  exact (reducedDivided_map_tmul g hg ha hb hd hA hB ⟨x, hx⟩ ⟨y, hy⟩ ht').symm

include ht hθ in
/-- Agreement to a controlled order implies equality in the twisted quotient. -/
theorem reducedDivided_eq_of_sub_mem (i n : ℕ) (x y : fil θ (span {d}) i)
    (h : x.val - y.val ∈ I ^ (n + k * i + (i + 1))) :
    reducedDivided θ r hd i n x = reducedDivided θ r hd i n y := by
  have h' := dividedFrobenius_sub_mem_sup hd ht hθ i n 1 x y h
  rw [pow_one] at h'
  exact Ideal.Quotient.eq.mpr h'

/-- The divided map of the closed filtration, reduced to precision `n`. -/
abbrev closedConvolutionDivided (i n : ℕ) :=
  (reducedDivided θ r hd i n).comp
    (Submodule.inclusion (closedConvolution_le_fil g hg ha hb hd ht hθ hD i))

/-- The exact image at each precision is the span of the pure divided
tensors with twisted scalars. No tensor flatness is required. -/
theorem range_closedConvolutionDivided (i n : ℕ) :
    (closedConvolutionDivided g hg ha hb hd ht hθ hD i n).range = U i,n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp
      (((Submodule.mem_iInf _).mp x.property) (n + k * i + (i + 1)))
    obtain ⟨v, hv, rfl⟩ := map_convolution_le_comap g hg ha hb hd hA hB i n hy
    let u := (Submodule.inclusion (closedConvolution_le_fil g hg ha hb hd ht hθ hD i)) x
    have he' : u.val - v.val ∈ I ^ (n + k * i + (i + 1)) := by
      change x.val - v.val ∈ _
      rw [← he, Submodule.subtype_apply, add_sub_cancel_left]
      exact hz
    change reducedDivided θ r hd i n u ∈ _
    rw [reducedDivided_eq_of_sub_mem hd ht hθ i n u v he']
    exact hv
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨l, j, rfl, x, y, hz⟩
    have hm : (x : A) ⊗ₜ[R] (y : B) ∈ M (l + j) :=
      (filtration φ (span {a})).tmul_mem_tensorProduct_ideal R (filtration ψ (span {b}))
        (a := l) (b := j) le_rfl (by rw [filtration_ideal]; exact x.property)
        (by rw [filtration_ideal]; exact y.property)
    have hl : g ((x : A) ⊗ₜ[R] (y : B)) ∈ L (l + j) :=
      map_le_closedConvolution g _ (Ideal.mem_map_of_mem g hm)
    refine ⟨⟨_, hl⟩, ?_⟩
    exact (reducedDivided_map_tmul g hg ha hb hd hA hB (r := r) (n := n) x y
      (closedConvolution_le_fil g hg ha hb hd ht hθ hD _ hl)).trans hz

/-- Projection from the reduction modulo the orientation to finite precision. -/
@[expose]
def reduceMod (r d : D) (n : ℕ) : D ⧸ span {d} →+* D ⧸ (span {r} ^ n ⊔ span {d}) :=
  Ideal.Quotient.factor le_sup_right

local notation "hclosed" => closedConvolution_le_fil g hg ha hb hd ht hθ hD

/-- The finite images are also the images of the graded divided map. -/
theorem range_reduceMod_grDivided_closedConvolution (i n : ℕ) :
    Set.range (fun x ↦ reduceMod r d n (grDividedFrobeniusOfLE θ hd (L) hclosed i x)) =
      (U i,n : Set (twist θ (D ⧸ J n))) := by
  rw [← range_closedConvolutionDivided g hg ha hb hd ht hθ hD hA hB]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      exact ⟨x, congrArg (reduceMod r d n)
        (grDividedFrobeniusOfLE_mk θ hd (L) hclosed x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    exact congrArg (reduceMod r d n) (grDividedFrobeniusOfLE_mk θ hd (L) hclosed x)

end TauCeti.Prismatic.Nygaard
