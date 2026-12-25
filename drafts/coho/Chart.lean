import Mathlib

universe u v

open Polynomial TensorProduct
open scoped LaurentPolynomial

namespace TauCeti.BlowupChart

variable {R : Type u} [CommRing R] (f g : R)

/-- the overlap -/
noncomputable abbrev rel : R[T;T⁻¹] :=
  LaurentPolynomial.C g * LaurentPolynomial.T 1 - LaurentPolynomial.C f

abbrev Overlap : Type u := R[T;T⁻¹] ⧸ Ideal.span {rel f g}

noncomputable abbrev π : R[T;T⁻¹] →ₐ[R] Overlap f g := Ideal.Quotient.mkₐ R _

lemma π_surj : Function.Surjective (π f g) := Ideal.Quotient.mk_surjective

lemma π_eq_zero {w} : π f g w = 0 ↔ ∃ a, a * rel f g = w :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton'

lemma hT : LaurentPolynomial.T (R := R) (-1) * LaurentPolynomial.T 1 = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

noncomputable def left : AdjoinRoot (C g * X - C f) →ₐ[R] Overlap f g :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (π f g (LaurentPolynomial.T 1)) (by
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
    have h1 : π f g (rel f g) = 0 := (π_eq_zero f g).mpr ⟨1, one_mul _⟩
    rw [map_sub, map_mul] at h1
    exact h1)

noncomputable def right : AdjoinRoot (C f * X - C g) →ₐ[R] Overlap f g :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (π f g (LaurentPolynomial.T (-1))) (by
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
    have h1 : π f g (LaurentPolynomial.C f * LaurentPolynomial.T (-1) - LaurentPolynomial.C g) = 0 :=
      (π_eq_zero f g).mpr ⟨-LaurentPolynomial.T (-1), by
        linear_combination -LaurentPolynomial.C g * hT (R := R)⟩
    rw [map_sub, map_mul] at h1
    exact h1)

lemma left_mk (P : R[X]) : left f g (AdjoinRoot.mk _ P) =
    π f g (Polynomial.toLaurent P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
    congr 1
    · exact (left f g).commutes a
    · congr 1
      exact AdjoinRoot.liftAlgHom_root ..

lemma right_mk (P : R[X]) : right f g (AdjoinRoot.mk _ P) =
    π f g (LaurentPolynomial.invert (Polynomial.toLaurent P)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
    congr 1
    · exact (right f g).commutes a
    · congr 1
      exact AdjoinRoot.liftAlgHom_root ..

/-- splitting into nonnegative and negative parts -/
lemma exists_split (w : R[T;T⁻¹]) : ∃ P Q : R[X],
    w = Polynomial.toLaurent P +
      LaurentPolynomial.T (-1) * LaurentPolynomial.invert (Polynomial.toLaurent Q) := by
  induction w using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, Q, rfl⟩ := hp
    obtain ⟨P', Q', rfl⟩ := hq
    exact ⟨P + P', Q + Q', by simp only [map_add]; ring⟩
  | C_mul_T n a =>
    rcases le_or_gt 0 n with hn | hn
    · lift n to ℕ using hn
      exact ⟨C a * X ^ n, 0, by simp [LaurentPolynomial.T_pow]⟩
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -1 + -(m : ℤ) := ⟨(-1 - n).toNat, by omega⟩
      refine ⟨0, C a * X ^ m, ?_⟩
      rw [LaurentPolynomial.T_add]
      simp only [map_zero, zero_add, map_mul, map_pow, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
        LaurentPolynomial.T_pow]
      rw [mul_left_comm]
      congr 3
      ring_nf

lemma surj (w : Overlap f g) : ∃ s t, left f g s - right f g t = w := by
  obtain ⟨w, rfl⟩ := π_surj f g w
  obtain ⟨P, Q, rfl⟩ := exists_split w
  refine ⟨AdjoinRoot.mk _ P, AdjoinRoot.mk _ (-(X * Q)), ?_⟩
  rw [left_mk, right_mk, ← map_sub]
  simp

/-- polynomials in `T` and in `T⁻¹` meet in constants -/
lemma const_of_eq (P Q : R[X])
    (h : Polynomial.toLaurent P = LaurentPolynomial.invert (Polynomial.toLaurent Q)) :
    ∃ r, P = C r ∧ Q = C r := by
  have hP (n : ℤ) := congrArg (fun q ↦ q.coeff n) h
  simp only [LaurentPolynomial.invert_apply, LaurentPolynomial.coeff_toLaurent] at hP
  have e (S : R[X]) (n : ℕ) : (Finsupp.mapDomain Nat.castEmbedding (AddMonoidAlgebra.coeff S))
      (n : ℤ) = S.coeff n := Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _
  have e' (S : R[X]) (n : ℕ) (hn : n ≠ 0) :
      (Finsupp.mapDomain Nat.castEmbedding (AddMonoidAlgebra.coeff S)) (-(n : ℤ)) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨m, hm⟩; simp at hm; omega)
  refine ⟨P.coeff 0, Polynomial.ext fun n ↦ ?_, Polynomial.ext fun n ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [coeff_C, if_neg hn, ← e, hP, e' _ _ hn]
  · rcases eq_or_ne n 0 with rfl | hn
    · have := hP 0
      rw [neg_zero] at this
      simpa [coeff_C] using (e Q 0).symm.trans (this.symm.trans (e P 0))
    · rw [coeff_C, if_neg hn, ← e, ← e' P n hn, hP, neg_neg]

lemma exact {s t} (h : left f g s = right f g t) :
    ∃ r, AdjoinRoot.of _ r = s ∧ AdjoinRoot.of _ r = t := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective s
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective t
  rw [left_mk, right_mk, ← sub_eq_zero, ← map_sub, π_eq_zero] at h
  obtain ⟨w, hw⟩ := h
  obtain ⟨U, V, rfl⟩ := exists_split w
  obtain ⟨r, hr, hr'⟩ := const_of_eq (P - U * (C g * X - C f)) (Q - V * (C f * X - C g)) (by
    simp only [map_sub, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
    linear_combination -hw +  LaurentPolynomial.C g * LaurentPolynomial.invert (Polynomial.toLaurent V) * hT (R := R))
  refine ⟨r, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_C, ← hr]; simp
  · rw [← AdjoinRoot.mk_C, ← hr']; simp

variable {A : Type u} [CommRing A] [Algebra A R] (M : Type u) [AddCommGroup M] [Module A M]

/-- surjectivity after tensoring -/
lemma surj_tensor (w : Overlap f g ⊗[A] M) : ∃ s t,
    ((left f g).toLinearMap.restrictScalars A).rTensor M s -
      ((right f g).toLinearMap.restrictScalars A).rTensor M t = w := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul w m =>
    obtain ⟨s, t, rfl⟩ := surj f g w
    exact ⟨s ⊗ₜ m, t ⊗ₜ m, by simp [TensorProduct.sub_tmul]⟩
  | add w w' h h' =>
    obtain ⟨s, t, rfl⟩ := h
    obtain ⟨s', t', rfl⟩ := h'
    exact ⟨s + s', t + t', by simp only [map_add]; abel⟩

/-- middle exactness after tensoring -/
lemma exact_tensor {s t}
    (h : ((left f g).toLinearMap.restrictScalars A).rTensor M s =
      ((right f g).toLinearMap.restrictScalars A).rTensor M t) :
    ∃ r : R ⊗[A] M, ((Algebra.ofId R (AdjoinRoot (C g * X - C f))).toLinearMap.restrictScalars A).rTensor M r = s ∧
      ((Algebra.ofId R (AdjoinRoot (C f * X - C g))).toLinearMap.restrictScalars A).rTensor M r = t := by
  let α := ((Algebra.ofId R (AdjoinRoot (C g * X - C f))).toLinearMap.restrictScalars A).prod
    ((Algebra.ofId R (AdjoinRoot (C f * X - C g))).toLinearMap.restrictScalars A)
  let β := ((left f g).toLinearMap.restrictScalars A).coprod
    (-(right f g).toLinearMap.restrictScalars A)
  have hαβ : Function.Exact α β := by
    rintro ⟨s, t⟩
    constructor
    · intro h0
      obtain ⟨r, hr, hr'⟩ := exact f g (s := s) (t := t) (by
        simpa [β, ← sub_eq_add_neg, sub_eq_zero] using h0)
      exact ⟨r, Prod.ext hr hr'⟩
    · rintro ⟨r, hr⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hr
      have h1 : left f g (algebraMap R _ r) = algebraMap R _ r := (left f g).commutes r
      have h2 : right f g (algebraMap R _ r) = algebraMap R _ r := (right f g).commutes r
      simp only [α, β, LinearMap.coprod_apply, LinearMap.prod_apply, LinearMap.neg_apply,
        ← sub_eq_add_neg]
      exact sub_eq_zero.mpr (h1.trans h2.symm)
  have hβ : Function.Surjective β := fun w ↦ by
    obtain ⟨s, t, h⟩ := surj f g w
    exact ⟨(s, t), by simpa [β, sub_eq_add_neg] using h⟩
  let e := TensorProduct.prodLeft A A (AdjoinRoot (C g * X - C f)) (AdjoinRoot (C f * X - C g)) M
  have h1 : β.rTensor M (e.symm (s, t)) = 0 := by
    have : β.rTensor M =
        (((left f g).toLinearMap.restrictScalars A).rTensor M).coprod
          (-((right f g).toLinearMap.restrictScalars A).rTensor M) ∘ₗ e.toLinearMap := by
      refine TensorProduct.ext' fun ⟨a, b⟩ m ↦ ?_
      simp [e, β, TensorProduct.neg_tmul, TensorProduct.add_tmul, TensorProduct.sub_tmul,
        sub_eq_add_neg]
    rw [this]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.coprod_apply, LinearMap.neg_apply]
    rw [h, add_neg_cancel]
  obtain ⟨r, hr⟩ := (rTensor_exact M hαβ hβ _).mp h1
  have h3 : e.toLinearMap ∘ₗ α.rTensor M =
      (((Algebra.ofId R (AdjoinRoot (C g * X - C f))).toLinearMap.restrictScalars A).rTensor M).prod
      (((Algebra.ofId R (AdjoinRoot (C f * X - C g))).toLinearMap.restrictScalars A).rTensor M) := by
    refine TensorProduct.ext' fun a m ↦ ?_
    simp [e, α]
  have h4 := DFunLike.congr_fun h3 r
  simp only [LinearMap.comp_apply, hr, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h4
  exact ⟨r, congrArg Prod.fst h4.symm, congrArg Prod.snd h4.symm⟩

/-- the kernel is nil -/
lemma isNilpotent_of_tensor {B : Type u} [CommRing B] [Algebra A B] {c : R ⊗[A] B}
    (h₁ : Algebra.TensorProduct.map ((Algebra.ofId R (AdjoinRoot (C g * X - C f))).restrictScalars A)
      (AlgHom.id A B) c = 0)
    (h₂ : Algebra.TensorProduct.map ((Algebra.ofId R (AdjoinRoot (C f * X - C g))).restrictScalars A)
      (AlgHom.id A B) c = 0) : IsNilpotent c := by
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro P (hP : P.IsPrime)
  let κ := P.ResidueField
  let φ : R ⊗[A] B →ₐ[A] κ := IsScalarTower.toAlgHom A _ κ
  suffices φ c = 0 from (Ideal.ker_algebraMap_residueField P).le this
  let φR : R →ₐ[A] κ := φ.comp Algebra.TensorProduct.includeLeft
  let φB : B →ₐ[A] κ := φ.comp Algebra.TensorProduct.includeRight
  have key {S : Type u} [CommRing S] [Algebra A S] (j : R →ₐ[A] S) (ψ : S →ₐ[A] κ)
      (hψ : ψ.comp j = φR) (hc : Algebra.TensorProduct.map j (AlgHom.id A B) c = 0) : φ c = 0 := by
    have : (Algebra.TensorProduct.lift ψ φB (fun _ _ ↦ Commute.all _ _)).comp
        (Algebra.TensorProduct.map j (AlgHom.id A B)) = φ := by
      refine Algebra.TensorProduct.ext' fun x b ↦ ?_
      have hx : ψ (j x) = φ (x ⊗ₜ 1) := DFunLike.congr_fun hψ x
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.lift_tmul, hx, φB, Algebra.TensorProduct.includeRight_apply,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← this, AlgHom.comp_apply, hc, map_zero]
  by_cases hg : φR g = 0
  · have h0 : (C f * X - C g).eval₂ (φR : R →+* κ) 0 = 0 := by simp [hg]
    refine key _ (AdjoinRoot.liftAlgHom _ φR 0 h0) ?_ h₂
    exact AlgHom.ext fun r ↦ AdjoinRoot.liftAlgHom_of (p := C f * X - C g) φR 0 h0 r
  · have h0 : (C g * X - C f).eval₂ (φR : R →+* κ) (φR f / φR g) = 0 := by
      simp [mul_div_cancel₀ _ hg]
    refine key _ (AdjoinRoot.liftAlgHom _ φR _ h0) ?_ h₁
    exact AlgHom.ext fun r ↦ AdjoinRoot.liftAlgHom_of (p := C g * X - C f) φR _ h0 r

end TauCeti.BlowupChart
