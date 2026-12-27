/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTransportFrobenius
public import TauCeti.RingTheory.FilteredAlgebra.TensorProduct.Basic

/-!
# Convolution of Nygaard filtrations

For the tensor product step of Bhatt–Scholze, Proposition 12.8, we compare the
ordinary total-degree filtration with Nygaard and compute its divided image.
The tensor product is algebraic. Passage to prismatic completed tensor products
and injectivity of the map on convolution grades are separate questions.
-/

public noncomputable section

open Ideal TensorProduct CategoryTheory

namespace TauCeti.Prismatic.Nygaard

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- A bound on the total-degree ideal can be checked on pure tensors
whose two indices add up to the specified degree. -/
theorem tensorProduct_le_iff (F : AlgFiltration A) (G : AlgFiltration B)
    (n : ℕ) (P : Ideal (A ⊗[R] B)) :
    (F.tensorProduct R G).ideal n ≤ P ↔
      ∀ i j, i + j = n → ∀ x ∈ F.ideal i, ∀ y ∈ G.ideal j, x ⊗ₜ[R] y ∈ P := by
  constructor
  · exact fun h i j hij _ hx _ hy ↦
      h (F.tmul_mem_tensorProduct_ideal R G hij.ge hx hy)
  · intro h z hz
    rw [AlgFiltration.mem_tensorProduct_ideal_iff] at hz
    suffices tensorFiltrationTail (fun i ↦ (F.ideal i).restrictScalars R)
        (fun j ↦ (G.ideal j).restrictScalars R) n ≤ P.restrictScalars R from this hz
    rw [tensorFiltrationTail_eq_iSup_add_eq (fun i ↦ (F.ideal i).restrictScalars R)
      (fun j ↦ (G.ideal j).restrictScalars R) (fun _ _ hij _ hx ↦ F.antitone hij hx)
      (fun _ _ hij _ hy ↦ G.antitone hij hy)]
    simp only [iSup_le_iff, Submodule.map₂_le, TensorProduct.mk_apply]
    exact h

variable {φ : A →+* A} {ψ : B →+* B} {θ : A ⊗[R] B →+* A ⊗[R] B}
  {a : A} {b : B} {d : A ⊗[R] B}

/-- The total-degree tensor filtration of the two principal Nygaard filtrations. -/
abbrev convolution (R : Type*) [CommRing R] [Algebra R A] [Algebra R B]
    (φ : A →+* A) (ψ : B →+* B) (a : A) (b : B) :=
  (filtration φ (span {a})).tensorProduct R (filtration ψ (span {b}))

variable (hθ : ∀ x y, θ (x ⊗ₜ[R] y) = φ x ⊗ₜ[R] ψ y)
  (ha : a ⊗ₜ[R] (1 : B) = d) (hb : (1 : A) ⊗ₜ[R] b = d)

include hθ ha hb in
private theorem pow_mul_tmul {i j : ℕ} {x u : A} {y v : B}
    (hx : a ^ i * u = φ x) (hy : b ^ j * v = ψ y) :
    d ^ (i + j) * (u ⊗ₜ[R] v) = θ (x ⊗ₜ[R] y) := by
  rw [hθ, ← hx, ← hy, pow_add, ← congrArg (· ^ i) ha, ← congrArg (· ^ j) hb]
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

include hθ ha hb in
/-- The convolution always satisfies the Nygaard divisibility bound. -/
theorem convolution_le_fil (n : ℕ) :
    (convolution R φ ψ a b).ideal n ≤ fil θ (span {d}) n := by
  refine (tensorProduct_le_iff _ _ _ _).mpr fun i j hij x hx y hy ↦ ?_
  subst n
  rw [filtration_ideal] at hx hy
  obtain ⟨u, hu⟩ := mem_fil_span_singleton_iff.mp hx
  obtain ⟨v, hv⟩ := mem_fil_span_singleton_iff.mp hy
  exact mem_fil_span_singleton_iff.mpr ⟨_, (pow_mul_tmul hθ ha hb hu.symm hv.symm).symm⟩

variable (hA : IsRegular a) (hB : IsRegular b) (hd : IsRegular d)

/-- Pure generators of the image in the twisted reduction. The factors are
divided in their own rings before taking the tensor and reducing. -/
def convolutionGenerators (θ : A ⊗[R] B →+* A ⊗[R] B) (d : A ⊗[R] B)
    (φ : A →+* A) (ψ : B →+* B) (hA : IsRegular a) (hB : IsRegular b) (n : ℕ) :
    Set (twist θ ((A ⊗[R] B) ⧸ span {d})) :=
  {z | ∃ i j, i + j = n ∧ ∃ (x : fil φ (span {a}) i) (y : fil ψ (span {b}) j),
    Ideal.Quotient.mk (span {d}) (dividedFrobenius φ hA i x ⊗ₜ[R] dividedFrobenius ψ hB j y) =
      (show (A ⊗[R] B) ⧸ span {d} from z)}

include hθ ha hb in
/-- Dividing a pure tensor of total order `i+j` divides the factors separately. -/
theorem dividedFrobenius_tmul {i j : ℕ}
    (x : fil φ (span {a}) i) (y : fil ψ (span {b}) j)
    (h : (x : A) ⊗ₜ[R] (y : B) ∈ fil θ (span {d}) (i + j)) :
    dividedFrobenius θ hd (i + j) ⟨_, h⟩ =
      dividedFrobenius φ hA i x ⊗ₜ[R] dividedFrobenius ψ hB j y :=
  (dividedFrobenius_eq_iff hd).mpr (pow_mul_tmul hθ ha hb
    (pow_mul_dividedFrobenius hA x) (pow_mul_dividedFrobenius hB y))

local notation "M" => AlgFiltration.ideal (convolution R φ ψ a b)
local notation "G" => convolutionGenerators θ d φ ψ hA hB

/-- The restricted divided Frobenius as a linear map into the twisted reduction. -/
abbrev convolutionDivided (n : ℕ) :=
  (ModuleCat.ofHom (Submodule.inclusion (convolution_le_fil hθ ha hb n)) ≫
    dividedToTwist θ hd n ≫ twistMod θ d).hom

include hA hB in
/-- The exact divided image of the total-degree tensor filtration is the
span of pure divided tensors, with scalars acting through Frobenius. -/
theorem range_convolutionDivided (n : ℕ) :
    (convolutionDivided hθ ha hb hd n).range = Submodule.span (A ⊗[R] B) (G n) := by
  let L := fil θ (span {d}) n
  let q := (dividedToTwist θ hd n ≫ twistMod θ d).hom
  let U := Submodule.span (A ⊗[R] B) (G n)
  let P : Ideal (A ⊗[R] B) := (U.comap q).map L.subtype
  apply le_antisymm
  · have hle : M n ≤ P := by
      refine (tensorProduct_le_iff _ _ _ _).mpr fun i j hij x hx y hy ↦ ?_
      rw [filtration_ideal] at hx hy
      have ht : x ⊗ₜ[R] y ∈ L := by
        apply convolution_le_fil hθ ha hb n
        exact (filtration φ (span {a})).tmul_mem_tensorProduct_ideal R
          (filtration ψ (span {b})) hij.ge (by rwa [filtration_ideal]) (by rwa [filtration_ideal])
      refine ⟨⟨_, ht⟩, ?_, rfl⟩
      change Ideal.Quotient.mk (span {d}) (dividedFrobenius θ hd n ⟨_, ht⟩) ∈ U
      refine Submodule.subset_span ⟨i, j, hij, ⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
      subst n
      exact congrArg (Ideal.Quotient.mk (span {d}))
        (dividedFrobenius_tmul hθ ha hb hA hB hd ⟨x, hx⟩ ⟨y, hy⟩ ht).symm
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, he⟩ := hle x.property
    have he' : y = ⟨x.val, convolution_le_fil hθ ha hb n x.property⟩ := Subtype.ext he
    subst y
    exact hy
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨i, j, rfl, x, y, hz⟩
    have ht : (x : A) ⊗ₜ[R] (y : B) ∈ M (i + j) :=
      (filtration φ (span {a})).tmul_mem_tensorProduct_ideal R (filtration ψ (span {b}))
        (a := i) (b := j) le_rfl (by rw [filtration_ideal]; exact x.property)
        (by rw [filtration_ideal]; exact y.property)
    refine ⟨⟨_, ht⟩, ?_⟩
    exact (congrArg (Ideal.Quotient.mk (span {d}))
      (dividedFrobenius_tmul hθ ha hb hA hB hd x y (convolution_le_fil hθ ha hb _ ht))).trans hz

/-- The graded divided map has the same image, since every grade class
lifts to the corresponding step. -/
theorem range_grDividedFrobeniusOfLE_convolution (n : ℕ) :
    Set.range (grDividedFrobeniusOfLE θ hd M (convolution_le_fil hθ ha hb) n) =
      (Submodule.span (A ⊗[R] B) (G n) : Set (twist θ ((A ⊗[R] B) ⧸ span {d}))) := by
  rw [← range_convolutionDivided hθ ha hb hA hB hd]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [grDividedFrobeniusOfLE_mk]
      exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Submodule.Quotient.mk x, grDividedFrobeniusOfLE_mk θ hd M _ x⟩

/-- If the left Frobenius is invertible and the two inverse images of the
generators agree in the tensor product, convolution is simply extension of
the right filtration. No flatness of either factor is needed. -/
theorem convolution_of_left_equiv (σ : A ≃+* A) {u : A} {v : B}
    (hu : σ u = a) (hv : ψ v = b) (he : u ⊗ₜ[R] (1 : B) = (1 : A) ⊗ₜ[R] v)
    (n : ℕ) :
    (convolution R (σ : A →+* A) ψ a b).ideal n =
      (fil ψ (span {b}) n).map (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) := by
  apply le_antisymm
  · refine (tensorProduct_le_iff _ _ _ _).mpr fun i j hij x hx y hy ↦ ?_
    subst n
    rw [filtration_ideal, fil_span_singleton_of_ringEquiv σ hu, mem_span_singleton] at hx
    obtain ⟨w, rfl⟩ := hx
    rw [filtration_ideal] at hy
    have hv' : v ^ i ∈ fil ψ (span {b}) i := by
      rw [mem_fil_span_singleton_iff, map_pow, hv]
    have hm := mul_mem_fil hv' hy
    have hxy : (u ^ i * w) ⊗ₜ[R] y = (w ⊗ₜ[R] (1 : B)) *
        ((1 : A) ⊗ₜ[R] (v ^ i * y)) := by
      calc
        _ = (u ⊗ₜ[R] (1 : B)) ^ i * (w ⊗ₜ[R] y) := by
          simp only [Algebra.TensorProduct.tmul_pow, one_pow,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        _ = _ := by
          rw [he]
          simp only [Algebra.TensorProduct.tmul_pow, one_pow,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [hxy]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hm)
  · rw [Ideal.map_le_iff_le_comap]
    have h := (filtration (σ : A →+* A) (span {a})).ideal_le_comap_includeRight R
      (filtration ψ (span {b})) n
    rw [filtration_ideal] at h
    exact h

end TauCeti.Prismatic.Nygaard
