import AppNU
import TauCeti.RingTheory.PiTensorProduct.Equiv
import TauCeti.RingTheory.Perfect.TensorProduct

universe u w

open TensorProduct CategoryTheory

namespace TauCeti.Amitsur

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime]

/-- iterated powers are bijective on tensor powers of a perfect algebra -/
lemma bijective_pow_tensorPower [ExpChar A p] [PerfectRing A p] [ExpChar B p] [PerfectRing B p]
    (n : ℕ) : Function.Bijective (fun x : ⨂[A] _ : Fin (n + 1), B ↦ x ^ p) := by
  have transport {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
      (e : R ≃ₐ[A] S) (h : Function.Bijective (fun x : S ↦ x ^ p)) :
      Function.Bijective (fun x : R ↦ x ^ p) := by
    have h' := (e.symm.bijective.comp h).comp e.bijective
    simpa [Function.comp_def] using h'
  induction n with
  | zero =>
    exact transport (PiTensorProduct.subsingletonAlgEquiv 0 fun _ : Fin 1 ↦ B)
      (PerfectRing.bijective_frobenius (R := B) (p := p))
  | succ n ih =>
    let e₁ := PiTensorProduct.reindexAlgEquiv (R := A) (fun _ : Fin (n + 2) ↦ B) (finSuccEquiv (n + 1))
    let e₂ := PiTensorProduct.optionAlgEquiv (R := A) (fun _ : Option (Fin (n + 1)) ↦ B)
    refine transport (e₁.trans e₂) ?_
    rcases subsingleton_or_nontrivial (⨂[A] _ : Fin (n + 1), B) with hs | hs
    · have : Subsingleton ((⨂[A] _ : Fin (n + 1), B) ⊗[A] B) := Module.subsingleton (⨂[A] _ : Fin (n + 1), B) _
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩
    · have hA : (p : A) = 0 := by
        have := (expChar_prime_iff (R := A) (Fact.out : p.Prime)).1 inferInstance
        exact CharP.cast_eq_zero A p
      have : CharP (⨂[A] _ : Fin (n + 1), B) p :=
        (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
          rw [← map_natCast (algebraMap A _), hA, map_zero])
      have : ExpChar (⨂[A] _ : Fin (n + 1), B) p := .prime Fact.out
      have : PerfectRing (⨂[A] _ : Fin (n + 1), B) p := ⟨ih⟩
      exact PerfectRing.bijective_frobenius (R := (⨂[A] _ : Fin (n + 1), B) ⊗[A] B) (p := p)

variable {p}

lemma pow_bijective {R : Type u} [CommRing R] (h : Function.Bijective (fun x : R ↦ x ^ p)) (e : ℕ) :
    Function.Bijective (fun x : R ↦ x ^ p ^ e) := by
  induction e with
  | zero => simpa [Function.Bijective, Function.Injective, Function.Surjective] using ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩
  | succ e ih =>
    have := h.comp ih
    simpa [Function.comp_def, ← pow_mul, pow_succ] using this

variable [ExpChar A p] [PerfectRing A p] [ExpChar B p] [PerfectRing B p]

lemma natCast_zero : (p : A) = 0 := by
  have := (expChar_prime_iff (R := A) (Fact.out : p.Prime)).1 inferInstance
  exact CharP.cast_eq_zero A p

include p

/-- exactness in positive degrees, trivial coefficients -/
theorem exact_tensorPowerDifferential (h : (algebraMap A B).IsVCover) (n : ℕ) :
    Function.Exact (tensorPowerDifferential (R := A) B n)
      (tensorPowerDifferential (R := A) B (n + 1)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨e, y, hy⟩ := exists_differential_eq_pow p natCast_zero h n z hz
    obtain ⟨y, rfl⟩ := (pow_bijective (bijective_pow_tensorPower (A := A) (B := B) p n) e).2 y
    refine ⟨y, (pow_bijective (bijective_pow_tensorPower (A := A) (B := B) p (n + 1)) e).1 ?_⟩
    refine (AlgComplex.map_pow_of_mem p ?_ (tensorPowerDifferential_mem A B n) e y).symm.trans hy
    rw [← map_natCast (algebraMap A _), natCast_zero, map_zero]
  · rintro ⟨y, rfl⟩
    exact tensorPowerDifferential_comp A B n y

/-- exactness at the augmentation, trivial coefficients -/
theorem exact_algebraMap (h : (algebraMap A B).IsVCover) :
    Function.Exact (Algebra.linearMap A (⨂[A] _ : Fin 1, B))
      (tensorPowerDifferential (R := A) B 0) := by
  intro z
  constructor
  · intro hz
    obtain ⟨e, a, ha⟩ := exists_algebraMap_eq_pow p natCast_zero h z hz
    obtain ⟨a, rfl⟩ := (pow_bijective (PerfectRing.bijective_frobenius (R := A) (p := p)) e).2 a
    refine ⟨a, (pow_bijective (bijective_pow_tensorPower (A := A) (B := B) p 0) e).1 ?_⟩
    exact (map_pow (algebraMap A (⨂[A] _ : Fin 1, B)) a _).symm.trans ha
  · rintro ⟨a, rfl⟩
    exact tensorPowerDifferential_algebraMap A B a

theorem injective_algebraMap (h : (algebraMap A B).IsVCover) :
    Function.Injective (Algebra.linearMap A (⨂[A] _ : Fin 1, B)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨e, he⟩ := isNilpotent_of_algebraMap p natCast_zero h a ha
  exact (pow_bijective (PerfectRing.bijective_frobenius (R := A) (p := p)) e).1
    (he.trans (zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).symm)

variable (M : Type w) [AddCommGroup M] [Module A M]

omit [Fact p.Prime] [ExpChar A p] [PerfectRing A p] [ExpChar B p] [PerfectRing B p] in
omit p in
lemma indexedDifferential_eq (n : ℕ) :
    indexedDifferential (R := A) B M n = (tensorPowerDifferential (R := A) B n).rTensor M := by
  refine TensorProduct.ext' fun x m ↦ ?_
  simp only [indexedDifferential, tensorPowerDifferential, LinearMap.sum_apply,
    LinearMap.rTensor_tmul, TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun j _ ↦ (map_zsmul ((TensorProduct.mk A _ M).flip m) _ _).symm

variable [Module.Flat A M]
include p

/-- **Target, positive degrees.** -/
theorem exact_differential_of_isVCover (h : (algebraMap A B).IsVCover) (n : ℕ) :
    Function.Exact (differential (R := A) B M n) (differential (R := A) B M (n + 1)) := by
  have hE (n : ℕ) : indexedDifferential (R := A) B M n ∘ₗ
      (indexedTensorEquiv (R := A) B M n).toLinearMap =
      (indexedTensorEquiv (R := A) B M (n + 1)).toLinearMap ∘ₗ differential (R := A) B M n :=
    LinearMap.ext fun x ↦ (indexedTensorEquiv_differential (R := A) B M n x).symm
  refine (Function.Exact.iff_of_ladder_linearEquiv (hE n) (hE (n + 1))).mp ?_
  rw [indexedDifferential_eq, indexedDifferential_eq]
  exact Module.Flat.rTensor_exact M (exact_tensorPowerDifferential (p := p) h n)

omit [Fact p.Prime] [ExpChar A p] [PerfectRing A p] [ExpChar B p] [PerfectRing B p] in
omit p in
omit [Module.Flat A M] in
lemma indexedTensorEquiv_mk_one : (indexedTensorEquiv (R := A) B M 0).toLinearMap ∘ₗ
    TensorProduct.mk A B M 1 = (Algebra.linearMap A (⨂[A] _ : Fin 1, B)).rTensor M ∘ₗ
      (TensorProduct.lid A M).symm.toLinearMap := by
  ext m
  have h := indexedTensorEquiv_pureCochain (R := A) B M 0 (fun _ ↦ 1) m
  simp only [pureCochain] at h
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
  exact h

/-- **Target, degree zero.** -/
theorem exact_augmentation_of_isVCover (h : (algebraMap A B).IsVCover) :
    Function.Exact (TensorProduct.mk A B M 1) (differential (R := A) B M 0) := by
  have hE : indexedDifferential (R := A) B M 0 ∘ₗ
      (indexedTensorEquiv (R := A) B M 0).toLinearMap =
      (indexedTensorEquiv (R := A) B M 1).toLinearMap ∘ₗ differential (R := A) B M 0 :=
    LinearMap.ext fun x ↦ (indexedTensorEquiv_differential (R := A) B M 0 x).symm
  refine (Function.Exact.iff_of_ladder_linearEquiv (indexedTensorEquiv_mk_one M).symm hE).mp ?_
  rw [indexedDifferential_eq]
  exact Module.Flat.rTensor_exact M (exact_algebraMap (p := p) h)

/-- **Target, degree -1.** -/
theorem injective_augmentation_of_isVCover (h : (algebraMap A B).IsVCover) :
    Function.Injective (TensorProduct.mk A B M 1) := by
  have h1 := (Module.Flat.rTensor_preserves_injective_linearMap (M := M) _
    (injective_algebraMap (p := p) h)).comp (TensorProduct.lid A M).symm.injective
  refine Function.Injective.of_comp (f := indexedTensorEquiv (R := A) B M 0) ?_
  exact fun x y hxy ↦ h1 (((DFunLike.congr_fun (indexedTensorEquiv_mk_one (B := B) M) x).symm.trans
    hxy).trans (DFunLike.congr_fun (indexedTensorEquiv_mk_one M) y))

/-- **Target, roadmap form.** -/
theorem exactAt_amitsur_succ_of_isVCover (h : (algebraMap A B).IsVCover) (n : ℕ) :
    (complex (R := A) B M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1)
    ((ComplexShape.up _).prev_eq' (by rfl)) ((ComplexShape.up _).next_eq' (by rfl)),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((complex (R := A) B M).d n (n + 1))
    ((complex (R := A) B M).d (n + 1) (n + 1 + 1))
  rw [complex_d, complex_d]
  exact exact_differential_of_isVCover (p := p) M h n

end TauCeti.Amitsur
#print axioms TauCeti.Amitsur.exactAt_amitsur_succ_of_isVCover
#print axioms TauCeti.Amitsur.exact_augmentation_of_isVCover
#print axioms TauCeti.Amitsur.injective_augmentation_of_isVCover
