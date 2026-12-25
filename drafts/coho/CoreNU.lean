import VP
import Chart

universe u

open Polynomial TensorProduct

namespace TauCeti

/-- complex of algebras over `A` -/
structure AlgComplex (A : Type u) [CommRing A] where
  K : ℕ → Type u
  [ring : ∀ n, CommRing (K n)]
  [alg : ∀ n, Algebra A (K n)]
  d : ∀ n, K n →ₗ[A] K (n + 1)
  d_mem : ∀ n, d n ∈ AddSubgroup.closure {f : K n →ₗ[A] K (n + 1) | ∀ x y, f (x * y) = f x * f y}
  d_d : ∀ n x, d (n + 1) (d n x) = 0

namespace AlgComplex

attribute [instance] ring alg

variable {A : Type u} [CommRing A] (L : AlgComplex A)

/-- base-changed differential -/
noncomputable abbrev dR (R : Type u) [CommRing R] [Algebra A R] (n : ℕ) :
    R ⊗[A] L.K n →ₗ[R] R ⊗[A] L.K (n + 1) := (L.d n).baseChange R

lemma dR_dR (R : Type u) [CommRing R] [Algebra A R] (n : ℕ) (x : R ⊗[A] L.K n) :
    L.dR R (n + 1) (L.dR R n x) = 0 := by
  have : L.d (n + 1) ∘ₗ L.d n = 0 := LinearMap.ext (L.d_d n)
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, this]
  simp

/-- change of base ring -/
noncomputable abbrev map {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) (n : ℕ) : R ⊗[A] L.K n →ₐ[A] S ⊗[A] L.K n :=
  Algebra.TensorProduct.map f (AlgHom.id A _)

lemma map_dR {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) (n : ℕ) (x) : L.map f (n + 1) (L.dR R n x) = L.dR S n (L.map f n x) := by
  induction x with
  | tmul r k => simp
  | add x y hx hy => simp only [map_add, hx, hy]

lemma map_eq_rTensor {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) (n : ℕ) (x) : L.map f n x = f.toLinearMap.rTensor (L.K n) x := by
  induction x with
  | tmul r k => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
lemma natCast_eq_zero {B : Type u} [CommRing B] [Algebra A B] (hp : (p : A) = 0) : (p : B) = 0 := by
  rw [← map_natCast (algebraMap A B), hp, map_zero]

lemma sub_pow_p {B : Type u} [CommRing B] (hB : (p : B) = 0) (x y : B) (e : ℕ) :
    (x - y) ^ p ^ e = x ^ p ^ e - y ^ p ^ e := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact Subsingleton.elim _ _
  · have := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hB
    exact sub_pow_char_pow ..

/-- the base-changed differential is again an alternating sum of algebra maps -/
lemma dR_mem (R : Type u) [CommRing R] [Algebra A R] (n : ℕ) :
    L.dR R n ∈ AddSubgroup.closure
      {f : R ⊗[A] L.K n →ₗ[R] R ⊗[A] L.K (n + 1) | ∀ x y, f (x * y) = f x * f y} := by
  have h := L.d_mem n
  unfold dR
  generalize L.d n = f₀ at h
  induction h using AddSubgroup.closure_induction with
  | mem f hf =>
    refine AddSubgroup.subset_closure fun x y ↦ ?_
    induction x with
    | tmul r k =>
      induction y with
      | tmul s l => simp [hf k l]
      | add y y' h h' => rw [mul_add, map_add, h, h', map_add, mul_add]
    | add x x' h h' => rw [add_mul, map_add, h, h', map_add, add_mul]
  | zero => rw [LinearMap.baseChange_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [LinearMap.baseChange_add]; exact add_mem hf hg
  | neg f _ hf => rw [LinearMap.baseChange_neg]; exact neg_mem hf

/-- Frobenius commutes with alternating sums of algebra maps. -/
lemma map_pow_of_mem {B B' : Type u} [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B']
    (hB : (p : B') = 0) {f : B →ₗ[A] B'}
    (hf : f ∈ AddSubgroup.closure {f : B →ₗ[A] B' | ∀ x y, f (x * y) = f x * f y})
    (e : ℕ) (x : B) : f (x ^ p ^ e) = f x ^ p ^ e := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hneg (y : B') : (-y) ^ p ^ e = - y ^ p ^ e := by
    simpa [zero_pow hpe] using sub_pow_p p hB 0 y e
  induction hf using AddSubgroup.closure_induction with
  | mem f hf => 
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpe
    rw [hk]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, hf, ih, ← pow_succ]
  | zero => simp [zero_pow hpe]
  | add f g _ _ hf hg =>
    rw [LinearMap.add_apply, hf, hg, LinearMap.add_apply]
    have := sub_pow_p p hB (f x) (-g x) e
    rw [hneg] at this
    simpa using this.symm
  | neg f _ hf => rw [LinearMap.neg_apply, hf, LinearMap.neg_apply, hneg]

/-- Frobenius commutes with the differential. -/
lemma dR_pow (hp : (p : A) = 0) (R : Type u) [CommRing R] [Algebra A R] (n e : ℕ)
    (x : R ⊗[A] L.K n) : L.dR R n (x ^ p ^ e) = (L.dR R n x) ^ p ^ e :=
  map_pow_of_mem p (natCast_eq_zero p (A := A) hp) (L.dR_mem R n) e x

/-- exactness up to Frobenius at valuation rings -/
def ValExact : Prop := ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra A V]
  (n : ℕ) (z : V ⊗[A] L.K (n + 1)), L.dR V (n + 1) z = 0 →
    ∃ (e : ℕ) (y : V ⊗[A] L.K n), L.dR V n y = z ^ p ^ e

/-- base change of a complex -/
noncomputable def baseChange (R : Type u) [CommRing R] [Algebra A R] : AlgComplex R where
  K n := R ⊗[A] L.K n
  d n := L.dR R n
  d_mem n := L.dR_mem R n
  d_d n x := L.dR_dR R n x

lemma ValExact.baseChange {L : AlgComplex A} (h : L.ValExact p) (R : Type u) [CommRing R]
    [Algebra A R] : (L.baseChange R).ValExact p := by
  intro V _ _ _ _ n z hz
  let _ : Algebra A V := Algebra.compHom V (algebraMap A R)
  have : IsScalarTower A R V := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e (n : ℕ) : V ⊗[R] (R ⊗[A] L.K n) ≃ₐ[V] V ⊗[A] L.K n :=
    Algebra.TensorProduct.cancelBaseChange A R V V (L.K n)
  have he (n : ℕ) (x : V ⊗[R] (R ⊗[A] L.K n)) :
      e (n + 1) ((L.dR R n).baseChange V x) = L.dR V n (e n x) := by
    have : (e (n + 1)).toLinearMap ∘ₗ (L.dR R n).baseChange V =
        L.dR V n ∘ₗ (e n).toLinearMap := by
      refine TensorProduct.AlgebraTensorModule.ext fun v x ↦ ?_
      induction x with
      | tmul r k => simp [e]
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    exact DFunLike.congr_fun this x
  replace hz : (L.dR R (n + 1)).baseChange V z = 0 := hz
  change V ⊗[R] (R ⊗[A] L.K (n + 1)) at z
  obtain ⟨k, y, hy⟩ := h V n (e (n + 1) z) (by
    rw [← he, show (L.dR R (n + 1)).baseChange V z = 0 from hz, map_zero])
  refine ⟨k, (e n).symm y, (e (n + 1)).injective ?_⟩
  change e (n + 1) ((L.dR R n).baseChange V ((e n).symm y)) = e (n + 1) (z ^ p ^ k)
  rw [he, AlgEquiv.apply_symm_apply, hy, map_pow]

lemma tmul_pow_pow {R : Type u} [CommRing R] [Algebra A R] {n : ℕ} (z : L.K n) (e k : ℕ) :
    (1 ⊗ₜ z ^ p ^ e : R ⊗[A] L.K n) ^ p ^ k = 1 ⊗ₜ z ^ p ^ (e + k) := by
  rw [← pow_mul, ← pow_add]

lemma subsingleton_tensor {R M : Type u} [CommRing R] [Algebra A R] [AddCommGroup M] [Module A M]
    [Subsingleton M] : Subsingleton (R ⊗[A] M) := by
  suffices ∀ x : R ⊗[A] M, x = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  induction x with
  | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The class of `z` dies in degree `i + 1` over `R`, up to Frobenius. -/
def Dies (i : ℕ) (z : L.K (i + 1)) (R : Type u) [CommRing R] [Algebra A R] : Prop :=
  ∃ (e : ℕ) (y : R ⊗[A] L.K i), L.dR R i y = 1 ⊗ₜ z ^ p ^ e

variable {L p} {i : ℕ} {z : L.K (i + 1)}

lemma Dies.mono {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) : L.Dies p i z R → L.Dies p i z S := by
  rintro ⟨e, y, h⟩
  exact ⟨e, L.map f i y, by rw [← map_dR, h]; simp⟩

lemma Dies.raise (hp : (p : A) = 0) {R : Type u} [CommRing R] [Algebra A R] {e : ℕ}
    {y : R ⊗[A] L.K i} (h : L.dR R i y = 1 ⊗ₜ z ^ p ^ e) (k : ℕ) :
    L.dR R i (y ^ p ^ k) = 1 ⊗ₜ z ^ p ^ (e + k) := by
  rw [L.dR_pow p hp, h, tmul_pow_pow]

/-- A primitive up to a nilpotent error is a primitive up to Frobenius. -/
lemma dies_of_isNilpotent (hp : (p : A) = 0) {R : Type u} [CommRing R] [Algebra A R] {e : ℕ}
    {y : R ⊗[A] L.K i} (h : IsNilpotent (1 ⊗ₜ z ^ p ^ e - L.dR R i y)) : L.Dies p i z R := by
  obtain ⟨m, hm⟩ := h
  have hm' := pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt (n := m)).le hm
  rw [sub_pow_p p (natCast_eq_zero p (A := A) hp), ← L.dR_pow p hp, sub_eq_zero] at hm'
  refine ⟨e + m, y ^ p ^ m, hm'.symm.trans (tmul_pow_pow ..)⟩

lemma exists_of_map_eq_zero {R : Type u} [CommRing R] [Algebra A R] (I : Ideal R) (n : ℕ)
    {t : R ⊗[A] L.K n} (ht : L.map (Ideal.Quotient.mkₐ A I) n t = 0) :
    t ∈ LinearMap.range ((I.restrictScalars A).subtype.rTensor (L.K n)) := by
  rw [map_eq_rTensor] at ht
  exact (rTensor_exact (L.K n) (f := (I.restrictScalars A).subtype)
    (g := (Ideal.Quotient.mkₐ A I).toLinearMap) (fun x ↦ by
      simp [Ideal.Quotient.eq_zero_iff_mem]) Ideal.Quotient.mk_surjective t).mp ht

lemma dies_of_nil (hp : (p : A) = 0) {R : Type u} [CommRing R] [Algebra A R] {I : Ideal R}
    (hI : I ≤ nilradical R) : L.Dies p i z (R ⧸ I) → L.Dies p i z R := by
  rintro ⟨e, y, h⟩
  obtain ⟨y, rfl⟩ : ∃ y', L.map (Ideal.Quotient.mkₐ A I) i y' = y := by
    simp only [map_eq_rTensor]
    exact LinearMap.rTensor_surjective _ Ideal.Quotient.mk_surjective y
  refine dies_of_isNilpotent hp (e := e) (y := y) ?_
  obtain ⟨t, ht⟩ := exists_of_map_eq_zero (L := L) I (i + 1)
    (t := 1 ⊗ₜ z ^ p ^ e - L.dR R i y) (by rw [map_sub, map_dR, h]; simp)
  rw [← ht]
  clear ht
  induction t with
  | tmul a k =>
    obtain ⟨m, hm⟩ := hI a.2
    refine ⟨m, ?_⟩
    simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, Algebra.TensorProduct.tmul_pow]
    rw [show ((a : R) ^ m) = 0 from hm, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add]; exact Commute.isNilpotent_add (Commute.all _ _) hx hy

lemma dies_of_quot {R : Type u} [CommRing R] [Algebra A R] {c : Set (Ideal R)} (hc : c.Nonempty)
    (hdir : DirectedOn (· ≤ ·) c) (h : L.Dies p i z (R ⧸ sSup c)) :
    ∃ I ∈ c, L.Dies p i z (R ⧸ I) := by
  obtain ⟨e, y, h⟩ := h
  obtain ⟨y, rfl⟩ : ∃ y', L.map (Ideal.Quotient.mkₐ A (sSup c)) i y' = y := by
    simp only [map_eq_rTensor]
    exact LinearMap.rTensor_surjective _ Ideal.Quotient.mk_surjective y
  obtain ⟨t, ht⟩ := exists_of_map_eq_zero (L := L) (sSup c) (i + 1)
    (t := 1 ⊗ₜ z ^ p ^ e - L.dR R i y) (by rw [map_sub, map_dR, h]; simp)
  have key : ∃ I ∈ c, ∀ J, I ≤ J → L.map (Ideal.Quotient.mkₐ A J) (i + 1)
      (((sSup c).restrictScalars A).subtype.rTensor (L.K (i + 1)) t) = 0 := by
    clear ht
    induction t with
    | tmul a k =>
      obtain ⟨I, hI, ha⟩ := (Submodule.mem_sSup_of_directed hc hdir).mp a.2
      refine ⟨I, hI, fun J hJ ↦ ?_⟩
      have : (Ideal.Quotient.mkₐ A J) (a : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ha)
      simp [this]
    | add x y hx hy =>
      obtain ⟨I, hI, hx⟩ := hx
      obtain ⟨I', hI', hy⟩ := hy
      obtain ⟨J, hJ, h1, h2⟩ := hdir I hI I' hI'
      exact ⟨J, hJ, fun J' hJ' ↦ by rw [map_add, map_add, hx _ (h1.trans hJ'),
        hy _ (h2.trans hJ'), add_zero]⟩
  obtain ⟨I, hI, h0⟩ := key
  refine ⟨I, hI, e, L.map (Ideal.Quotient.mkₐ A I) i y, ?_⟩
  have := h0 I le_rfl
  rw [ht, map_sub, map_dR, sub_eq_zero] at this
  rw [← this]
  simp

/-- vanishing is already visible on a finitely generated subalgebra -/
lemma dies_of_fg {R : Type u} [CommRing R] [Algebra A R] (h : L.Dies p i z R) :
    ∃ B : Subalgebra A R, B.FG ∧ L.Dies p i z B := by
  obtain ⟨e, y, h⟩ := h
  obtain ⟨B, hB, y, rfl⟩ := TensorProduct.Algebra.exists_of_fg y
  rw [← map_eq_rTensor L B.val, ← map_dR, map_eq_rTensor] at h
  obtain ⟨B', hBB', hB', h⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq hB
    (t := L.dR B i y) (t' := 1 ⊗ₜ z ^ p ^ e) (h.trans (by simp))
  refine ⟨B', hB', e, L.map (Subalgebra.inclusion hBB') i y, ?_⟩
  rw [← map_dR, map_eq_rTensor, h]
  simp

lemma dies_of_union {K : Type u} [CommRing K] [Algebra A K] {c : Set (Subalgebra A K)}
    (hc : c.Nonempty) (hdir : DirectedOn (· ≤ ·) c)
    (h : L.Dies p i z (sSup c : Subalgebra A K)) : ∃ B ∈ c, L.Dies p i z B := by
  obtain ⟨B, ⟨s, hs⟩, h⟩ := dies_of_fg h
  have key : ∃ B' ∈ c, ∀ x ∈ s, (x : K) ∈ B' := by
    clear hs
    classical
    induction s using Finset.induction_on with
    | empty => obtain ⟨B', hB'⟩ := hc; exact ⟨B', hB', by simp⟩
    | insert a s _ ih =>
      obtain ⟨B₁, hB₁, h₁⟩ := ih
      obtain ⟨B₂, hB₂, h₂⟩ : ∃ B ∈ c, (a : K) ∈ B := by
        have := hc.to_subtype
        have ha : (a : K) ∈ ((sSup c : Subalgebra A K) : Set K) := a.2
        generalize (a : K) = x at ha ⊢
        rw [sSup_eq_iSup',
          Subalgebra.coe_iSup_of_directed hdir.directed_val, Set.mem_iUnion] at ha
        exact ha.elim fun B hB ↦ ⟨B, B.2, hB⟩
      obtain ⟨B₃, hB₃, h13, h23⟩ := hdir _ hB₁ _ hB₂
      refine ⟨B₃, hB₃, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h23 h₂
      · exact h13 (h₁ x hx)
  obtain ⟨B', hB', hs'⟩ := key
  refine ⟨B', hB', h.mono (((sSup c).val.comp B.val).codRestrict B' ?_)⟩
  suffices B ≤ B'.comap (sSup c).val from fun x ↦ this x.2
  rw [← hs, Algebra.adjoin_le_iff]
  exact fun x hx ↦ hs' x hx

/-- The Frobenius-exactness of the complex in the degree below `i`, over all algebras. -/
def LowExact (L : AlgComplex A) (p : ℕ) : ℕ → Prop
  | 0 => Subsingleton (L.K 0)
  | j + 1 => ∀ (R : Type u) [CommRing R] [Algebra A R] (y : R ⊗[A] L.K (j + 1)),
      L.dR R (j + 1) y = 0 → ∃ (e : ℕ) (w : R ⊗[A] L.K j), L.dR R j w = y ^ p ^ e

lemma dies_of_chart (hp : (p : A) = 0) (hlow : L.LowExact p i)
    {R : Type u} [CommRing R] [Algebra A R] (f g : R)
    (h₁ : L.Dies p i z (AdjoinRoot (C g * X - C f)))
    (h₂ : L.Dies p i z (AdjoinRoot (C f * X - C g))) : L.Dies p i z R := by
  let ι₁ := (Algebra.ofId R (AdjoinRoot (C g * X - C f))).restrictScalars A
  let ι₂ := (Algebra.ofId R (AdjoinRoot (C f * X - C g))).restrictScalars A
  let j₁ := (BlowupChart.left f g).restrictScalars A
  let j₂ := (BlowupChart.right f g).restrictScalars A
  -- it is enough to find primitives that agree on the overlap
  suffices ∃ e y₁ y₂, L.dR _ i y₁ = 1 ⊗ₜ z ^ p ^ e ∧ L.dR _ i y₂ = 1 ⊗ₜ z ^ p ^ e ∧
      L.map j₁ i y₁ = L.map j₂ i y₂ by
    obtain ⟨e, y₁, y₂, h₁, h₂, h⟩ := this
    simp only [map_eq_rTensor] at h
    obtain ⟨y, rfl, rfl⟩ := BlowupChart.exact_tensor f g (L.K i) h
    refine dies_of_isNilpotent hp (e := e) (y := y)
      (BlowupChart.isNilpotent_of_tensor f g ?_ ?_)
    · refine (map_sub (L.map ι₁ (i + 1)) _ _).trans (sub_eq_zero.mpr ?_)
      rw [map_dR, map_eq_rTensor L ι₁ i]
      exact (by simp : L.map ι₁ (i + 1) (1 ⊗ₜ z ^ p ^ e) = 1 ⊗ₜ z ^ p ^ e).trans h₁.symm
    · refine (map_sub (L.map ι₂ (i + 1)) _ _).trans (sub_eq_zero.mpr ?_)
      rw [map_dR, map_eq_rTensor L ι₂ i]
      exact (by simp : L.map ι₂ (i + 1) (1 ⊗ₜ z ^ p ^ e) = 1 ⊗ₜ z ^ p ^ e).trans h₂.symm
  obtain ⟨e₁, y₁, h₁⟩ := h₁
  obtain ⟨e₂, y₂, h₂⟩ := h₂
  replace h₁ := Dies.raise hp h₁ e₂
  replace h₂ := Dies.raise hp h₂ e₁
  rw [add_comm e₂] at h₂
  generalize y₁ ^ p ^ e₂ = y₁ at h₁
  generalize y₂ ^ p ^ e₁ = y₂ at h₂
  cases i with
  | zero =>
    have : Subsingleton (L.K 0) := hlow
    have : Subsingleton (BlowupChart.Overlap f g ⊗[A] L.K 0) :=
      subsingleton_tensor
    exact ⟨_, y₁, y₂, h₁, h₂, Subsingleton.elim _ _⟩
  | succ j =>
    obtain ⟨k, w, hw⟩ := hlow (BlowupChart.Overlap f g) (L.map j₁ _ y₁ - L.map j₂ _ y₂) (by
      rw [map_sub, ← map_dR, ← map_dR, h₁, h₂]; simp)
    obtain ⟨w₁, w₂, rfl⟩ := BlowupChart.surj_tensor f g (L.K j) w
    refine ⟨e₁ + e₂ + k, y₁ ^ p ^ k - L.dR _ j w₁, y₂ ^ p ^ k - L.dR _ j w₂, ?_, ?_, ?_⟩
    · rw [map_sub, dR_dR, sub_zero, Dies.raise hp h₁ k]
    · rw [map_sub, dR_dR, sub_zero, Dies.raise hp h₂ k]
    · rw [sub_pow_p p (natCast_eq_zero p (A := A) hp), map_sub] at hw
      rw [map_sub, map_sub, map_dR, map_dR, map_pow, map_pow, map_eq_rTensor L j₁ j,
        map_eq_rTensor L j₂ j]
      exact sub_eq_sub_iff_sub_eq_sub.mp hw.symm

theorem exists_of_low (L : AlgComplex A) (hp : (p : A) = 0) (hL : L.ValExact p) {i : ℕ}
    (hlow : L.LowExact p i) (z : L.K (i + 1)) (hz : L.d (i + 1) z = 0) :
    ∃ (e : ℕ) (y : L.K i), L.d i y = z ^ p ^ e := by
  have hD : ValuativePred A (fun R _ _ ↦ L.Dies p i z R) := {
    mono := fun R S _ _ _ _ f ↦ Dies.mono f
    zero := fun R _ _ _ ↦ ⟨0, 0, by
      have : Subsingleton (R ⊗[A] L.K (i + 1)) :=
        Module.subsingleton R _
      exact Subsingleton.elim _ _⟩
    nil := fun R _ _ I hI ↦ dies_of_nil hp hI
    quot := fun R _ _ c hc hdir ↦ dies_of_quot hc hdir
    union := fun K _ _ c hc hdir ↦ dies_of_union hc hdir
    chart := fun R _ _ f g ↦ dies_of_chart hp hlow f g
    val := fun V _ _ _ _ ↦ by
      obtain ⟨e, y, hy⟩ := hL V i (1 ⊗ₜ z) (by simp [hz])
      exact ⟨e, y, by simpa using hy⟩ }
  obtain ⟨e, y, h⟩ := hD.holds
  refine ⟨e, TensorProduct.lid A _ y, ?_⟩
  have h1 (x : A ⊗[A] L.K i) : TensorProduct.lid A _ (L.dR A i x) =
      L.d i (TensorProduct.lid A _ x) := by
    induction x with
    | tmul a k => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← h1, h]
  exact (map_pow (Algebra.TensorProduct.lid A (L.K (i + 1))) _ _).trans (by simp)

/-- **Main theorem.** A complex of algebras in characteristic `p` that is exact over valuation rings
is exact up to Frobenius. -/
theorem exists_pow_mem_range (p : ℕ) [Fact p.Prime] (i : ℕ) : ∀ {A : Type u} [CommRing A]
    (L : AlgComplex A) (_ : (p : A) = 0) (_ : Subsingleton (L.K 0)) (_ : L.ValExact p)
    (z : L.K (i + 1)) (_ : L.d (i + 1) z = 0), ∃ (e : ℕ) (y : L.K i), L.d i y = z ^ p ^ e := by
  induction i with | zero => ?_ | succ j ih => ?_
  all_goals
    intro A _ L hp h₀ hL z hz
  · exact exists_of_low L hp hL (i := 0) h₀ z hz
  · exact exists_of_low L hp hL (i := j + 1) (fun R _ _ y hy ↦ ih (L.baseChange R)
      (natCast_eq_zero p (A := A) hp) subsingleton_tensor (hL.baseChange p R) y hy) z hz

end AlgComplex
end TauCeti

#print axioms TauCeti.AlgComplex.exists_pow_mem_range
