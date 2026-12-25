import Mathlib

/-! draft: valuative induction -/

universe u

open Polynomial

namespace TauCeti

/-- A predicate on algebras that holds on valuation rings holds everywhere. -/
structure ValuativePred (A : Type u) [CommRing A]
    (D : ∀ (R : Type u) [CommRing R] [Algebra A R], Prop) : Prop where
  mono : ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra A R] [Algebra A S],
    (R →ₐ[A] S) → D R → D S
  zero : ∀ (R : Type u) [CommRing R] [Algebra A R] [Subsingleton R], D R
  nil : ∀ (R : Type u) [CommRing R] [Algebra A R] (I : Ideal R), I ≤ nilradical R →
    D (R ⧸ I) → D R
  quot : ∀ (R : Type u) [CommRing R] [Algebra A R] (c : Set (Ideal R)), c.Nonempty →
    DirectedOn (· ≤ ·) c → D (R ⧸ sSup c) → ∃ I ∈ c, D (R ⧸ I)
  union : ∀ (K : Type u) [Field K] [Algebra A K] (c : Set (Subalgebra A K)), c.Nonempty →
    DirectedOn (· ≤ ·) c → D (sSup c : Subalgebra A K) → ∃ B ∈ c, D B
  chart : ∀ (R : Type u) [CommRing R] [Algebra A R] (f g : R),
    D (AdjoinRoot (C g * X - C f)) → D (AdjoinRoot (C f * X - C g)) → D R
  val : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra A V], D V

namespace ValuativePred

variable {A : Type u} [CommRing A] {D : ∀ (R : Type u) [CommRing R] [Algebra A R], Prop}
  (h : ValuativePred A D)

include h

/-- one chart -/
lemma of_quot_left {R : Type u} [CommRing R] [Algebra A R] {u v : R} (huv : u * v = 0)
    (hu : D (R ⧸ Ideal.span {u})) : D (AdjoinRoot (C v * X - C u)) := by
  let S := AdjoinRoot (C v * X - C u)
  have hx : algebraMap R S v * AdjoinRoot.root _ = algebraMap R S u := by
    have := AdjoinRoot.eval₂_root (C v * X - C u)
    simpa [sub_eq_zero, AdjoinRoot.algebraMap_eq, S] using this
  have hu2 : (algebraMap R S u) ^ 2 = 0 := by
    calc (algebraMap R S u) ^ 2 = algebraMap R S u * (algebraMap R S v * AdjoinRoot.root _) := by
          rw [hx, sq]
      _ = algebraMap R S (u * v) * AdjoinRoot.root _ := by rw [map_mul]; ring
      _ = 0 := by rw [huv, map_zero, zero_mul]
  refine h.nil S (Ideal.span {algebraMap R S u}) ?_ (h.mono _ _ ?_ hu)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨2, hu2⟩
  · refine Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ A _).comp
      (IsScalarTower.toAlgHom A R S)) ?_
    intro a ha
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact Ideal.mem_span_singleton'.mpr ⟨algebraMap R S b, (map_mul _ _ _).symm⟩

lemma of_mul_eq_zero {R : Type u} [CommRing R] [Algebra A R] {u v : R} (huv : u * v = 0)
    (hu : D (R ⧸ Ideal.span {u})) (hv : D (R ⧸ Ideal.span {v})) : D R :=
  h.chart R u v (h.of_quot_left huv hu) (h.of_quot_left (mul_comm u v ▸ huv) hv)

/-- quotients of quotients -/
lemma of_mul_mem {R : Type u} [CommRing R] [Algebra A R] {I : Ideal R} {u v : R}
    (huv : u * v ∈ I) (hu : D (R ⧸ (I ⊔ Ideal.span {u}))) (hv : D (R ⧸ (I ⊔ Ideal.span {v}))) :
    D (R ⧸ I) := by
  have key (w : R) (hw : D (R ⧸ (I ⊔ Ideal.span {w}))) :
      D ((R ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I w}) := by
    have e := (DoubleQuot.quotQuotEquivQuotSupₐ A I (Ideal.span {w})).symm
    rw [Ideal.map_span, Set.image_singleton] at e
    exact h.mono _ _ e.toAlgHom hw
  refine h.of_mul_eq_zero (u := Ideal.Quotient.mk I u) (v := Ideal.Quotient.mk I v) ?_
    (key u hu) (key v hv)
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr huv

/-- Zorn for ideals. -/
lemma exists_maximal_ideal {R : Type u} [CommRing R] [Algebra A R] (hR : ¬ D R) (J : Ideal R) :
    ∃ I : Ideal R, Maximal (fun I ↦ I ≤ J ∧ ¬ D (R ⧸ I)) I := by
  have h0 : ⊥ ∈ {I : Ideal R | I ≤ J ∧ ¬ D (R ⧸ I)} :=
    ⟨bot_le, fun hb ↦ hR (h.mono _ _ (AlgEquiv.quotientBot A R).toAlgHom hb)⟩
  obtain ⟨I, -, hI⟩ := zorn_le_nonempty₀ {I : Ideal R | I ≤ J ∧ ¬ D (R ⧸ I)}
    (fun c hc hch y hy ↦ ⟨sSup c, ⟨sSup_le fun I hI ↦ (hc hI).1, fun hD ↦ by
      obtain ⟨I, hI, hDI⟩ := h.quot R c ⟨y, hy⟩ hch.directedOn hD
      exact (hc hI).2 hDI⟩, fun I hI ↦ le_sSup hI⟩) ⊥ h0
  exact ⟨I, hI⟩

/-- kill a torsion ideal -/
lemma of_torsion {R : Type u} [CommRing R] [Algebra A R] (J : Ideal R) (g : R)
    (hJ : ∀ n ∈ J, ∃ m : ℕ, n * g ^ m = 0)
    (hg : ∀ (m : ℕ) (I : Ideal R), D (R ⧸ (I ⊔ Ideal.span {g ^ m}))) (hD : D (R ⧸ J)) : D R := by
  by_contra hR
  obtain ⟨I, ⟨hIJ, hI⟩, hmax⟩ := h.exists_maximal_ideal hR J
  suffices J ≤ I from hI (le_antisymm hIJ this ▸ hD)
  intro n hn
  by_contra hnI
  obtain ⟨m, hm⟩ := hJ n hn
  refine hI (h.of_mul_mem (u := n) (v := g ^ m) (hm ▸ I.zero_mem) ?_ (hg m I))
  by_contra hD'
  refine hnI (hmax (y := I ⊔ Ideal.span {n}) ⟨sup_le hIJ ?_, hD'⟩ le_sup_left
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self n)))
  rwa [Ideal.span_le, Set.singleton_subset_iff]

omit h in
lemma exists_mul_pow_eq {R : Type u} [CommRing R] (f g : R)
    (s : AdjoinRoot (C g * X - C f)) :
    ∃ (m : ℕ) (r : R), s * AdjoinRoot.of _ g ^ m = AdjoinRoot.of _ r := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective s
  have hx : AdjoinRoot.of (C g * X - C f) g * AdjoinRoot.root _ = AdjoinRoot.of _ f := by
    have := AdjoinRoot.eval₂_root (C g * X - C f)
    simpa [sub_eq_zero] using this
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨m, r, hr⟩ := hP
    obtain ⟨k, t, ht⟩ := hQ
    refine ⟨m + k, r * g ^ k + t * g ^ m, ?_⟩
    simp only [map_add, map_mul, map_pow, ← hr, ← ht]
    ring
  | monomial k a =>
    refine ⟨k, a * f ^ k, ?_⟩
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← hx]
    ring

lemma mem_of_maximal {K : Type u} [Field K] [Algebra A K] {P : Ideal A} [P.IsPrime]
    (hPK : RingHom.ker (algebraMap A K) = P)
    (hP : ∀ I : Ideal A, P < I → D (A ⧸ I))
    {R : Subalgebra A K} (hR : ∀ B : Subalgebra A K, R ≤ B → ¬ D B → B = R)
    {z : K} {f g : A} (hg : g ∉ P) (hz : algebraMap A K g * z = algebraMap A K f)
    (hD : ¬ D (AdjoinRoot (C (algebraMap A R g) * X - C (algebraMap A R f)))) : z ∈ R := by
  let S := AdjoinRoot (C (algebraMap A R g) * X - C (algebraMap A R f))
  let π₀ : S →ₐ[R] K := AdjoinRoot.liftAlgHom _ (Algebra.ofId R K) z (by
    simpa [sub_eq_zero, Algebra.ofId_apply] using hz)
  let π : S →ₐ[A] K := π₀.restrictScalars A
  have hπz : π (AdjoinRoot.root _) = z := by
    have h1 := AdjoinRoot.liftAlgHom_root (p := C (algebraMap A R g) * X - C (algebraMap A R f))
      (Algebra.ofId R K) z (by simpa [sub_eq_zero, Algebra.ofId_apply] using hz)
    exact h1
  have hπR (r : R) : π (algebraMap R S r) = r := π₀.commutes r
  have hS (I : Ideal S) (m : ℕ) : D (S ⧸ (I ⊔ Ideal.span {algebraMap A S g ^ m})) := by
    have hlt : P < P ⊔ Ideal.span {g ^ m} := by
      refine lt_of_le_of_ne le_sup_left fun he ↦ hg ?_
      refine Ideal.IsPrime.mem_of_pow_mem ‹_› m ?_
      rw [he]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    refine h.mono _ _ (Ideal.Quotient.liftₐ _ (Algebra.ofId A _) ?_) (hP _ hlt)
    intro a ha
    suffices P ⊔ Ideal.span {g ^ m} ≤
      RingHom.ker (algebraMap A (S ⧸ (I ⊔ Ideal.span {algebraMap A S g ^ m}))) from this ha
    refine sup_le (fun a ha ↦ ?_) ?_
    · have h0 : algebraMap A R a = 0 := Subtype.ext (by
        rw [← hPK] at ha
        exact ha)
      exact ((algebraMap R (S ⧸ (I ⊔ Ideal.span {algebraMap A S g ^ m}))).congr_arg h0).trans
        (map_zero _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right ?_)
      rw [← map_pow]
      exact Ideal.mem_span_singleton_self _
  have hker : ∀ n : S, n ∈ RingHom.ker (π : S →+* K) → ∃ m : ℕ, n * algebraMap A S g ^ m = 0 := by
    intro n hn
    obtain ⟨m, r, hr⟩ := exists_mul_pow_eq (algebraMap A R f) (algebraMap A R g) n
    refine ⟨m, ?_⟩
    have h1 := congrArg π hr
    have h3 : π n = 0 := hn
    rw [map_mul, h3, zero_mul] at h1
    have h2 : r = 0 := Subtype.ext ((hπR r).symm.trans h1.symm)
    rw [h2, map_zero] at hr
    exact hr
  have hD' : ¬ D (S ⧸ RingHom.ker (π : S →+* K)) := fun hq ↦
    hD (h.of_torsion (R := S) _ (algebraMap A S g) hker (fun m I ↦ hS I m) hq)
  have hrange : ¬ D π.range := fun hq ↦
    hD' (h.mono _ _ (Ideal.quotientKerEquivRange π).symm.toAlgHom hq)
  have := hR π.range (fun r hr ↦ ⟨algebraMap R S ⟨r, hr⟩, hπR ⟨r, hr⟩⟩) hrange
  rw [← this]
  exact ⟨_, hπz⟩

lemma isPrime_of_maximal {P : Ideal A} (hP : Maximal (fun I ↦ I ≤ ⊤ ∧ ¬ D (A ⧸ I)) P) :
    P.IsPrime := by
  refine ⟨fun ht ↦ hP.1.2 ?_, fun {a b} hab ↦ ?_⟩
  · have := Ideal.Quotient.subsingleton_iff.mpr ht
    exact h.zero _
  · by_contra! hab'
    have key (c : A) (hc : c ∉ P) : D (A ⧸ (P ⊔ Ideal.span {c})) := by
      by_contra hD
      exact hc (hP.2 ⟨le_top, hD⟩ le_sup_left
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)))
    exact hP.1.2 (h.of_mul_mem hab (key a hab'.1) (key b hab'.2))

/-- **Valuative induction.** -/
theorem holds : D A := by
  by_contra hA
  obtain ⟨P, hP⟩ := h.exists_maximal_ideal hA ⊤
  have := h.isPrime_of_maximal hP
  let K := FractionRing (A ⧸ P)
  let ι : (A ⧸ P) →ₐ[A] K := IsScalarTower.toAlgHom A (A ⧸ P) K
  have hι : Function.Injective ι := IsFractionRing.injective (A ⧸ P) K
  have hPK : RingHom.ker (algebraMap A K) = P := by
    ext a
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A (A ⧸ P) K]
    exact (map_eq_zero_iff ι hι).trans Ideal.Quotient.eq_zero_iff_mem
  have h0 : ι.range ∈ {B : Subalgebra A K | ¬ D B} := fun hD ↦
    hP.1.2 (h.mono _ _ (AlgEquiv.ofInjective ι hι).symm.toAlgHom hD)
  obtain ⟨R, -, hR⟩ := zorn_le_nonempty₀ {B : Subalgebra A K | ¬ D B}
    (fun c hc hch y hy ↦ ⟨sSup c, fun hD ↦ by
      obtain ⟨B, hB, hDB⟩ := h.union K c ⟨y, hy⟩ hch.directedOn hD
      exact hc hB hDB, fun I hI ↦ le_sSup hI⟩) _ h0
  have hlt (I : Ideal A) (hI : P < I) : D (A ⧸ I) := by
    by_contra hD
    exact hI.not_ge (hP.2 ⟨le_top, hD⟩ hI.le)
  have hmax (B : Subalgebra A K) (hB : R ≤ B) (hD : ¬ D B) : B = R :=
    le_antisymm (hR.2 hD hB) hB
  let V : ValuationSubring K := { R.toSubring with
    mem_or_inv_mem' := fun z ↦ by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ P) z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hgP : g ∉ P := fun hg ↦ nonZeroDivisors.ne_zero hb
        (Ideal.Quotient.eq_zero_iff_mem.mpr hg)
      have hgK : algebraMap A K g ≠ 0 := fun h0 ↦ hgP (hPK ▸ h0)
      by_cases hfP : f ∈ P
      · left
        have : (Ideal.Quotient.mk P) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfP
        rw [this, map_zero, zero_div]
        exact R.zero_mem
      have hfK : algebraMap A K f ≠ 0 := fun h0 ↦ hfP (hPK ▸ h0)
      by_cases hD : D (AdjoinRoot (C (algebraMap A R g) * X - C (algebraMap A R f)))
      · right
        refine h.mem_of_maximal hPK hlt hmax (f := g) (g := f) hfP ?_
          fun hD' ↦ hR.1 (h.chart R _ _ hD hD')
        rw [inv_div]
        exact mul_div_cancel₀ _ hfK
      · left
        exact h.mem_of_maximal hPK hlt hmax hgP (mul_div_cancel₀ _ hgK) hD }
  let _ : Algebra A V := inferInstanceAs (Algebra A R)
  exact hR.1 (h.val V)

end ValuativePred
end TauCeti

#print axioms TauCeti.ValuativePred.holds
