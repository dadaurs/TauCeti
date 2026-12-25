import CoreNU

universe u

open TensorProduct

namespace TauCeti.AlgComplex

variable {A : Type u} [CommRing A]

/-- Cocycles in positive degree have a `p`-power that is a coboundary. -/
def FrobExact (L : AlgComplex A) (p : ℕ) : Prop :=
  ∀ (n : ℕ) (z : L.K (n + 1)), L.d (n + 1) z = 0 → ∃ (e : ℕ) (y : L.K n), L.d n y = z ^ p ^ e

lemma valExact_iff (L : AlgComplex A) (p : ℕ) : L.ValExact p ↔
    ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra A V],
      (L.baseChange V).FrobExact p := Iff.rfl

/-- The cone of a map of complexes. `E` is indexed so that `E.K (n + 1)` is the target of
`P.K n`. -/
def cone (P E : AlgComplex A) (b : ∀ n, P.K n →ₐ[A] E.K (n + 1))
    (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)) : AlgComplex A where
  K n := P.K n × E.K n
  d n := LinearMap.inl A _ _ ∘ₗ P.d n ∘ₗ LinearMap.fst A _ _ +
    LinearMap.inr A _ _ ∘ₗ ((b n).toLinearMap ∘ₗ LinearMap.fst A _ _) -
    LinearMap.inr A _ _ ∘ₗ E.d n ∘ₗ LinearMap.snd A _ _
  d_mem n := by
    refine sub_mem (add_mem ?_ (AddSubgroup.subset_closure fun x y ↦ by simp)) ?_
    · have h := P.d_mem n
      generalize P.d n = f at h
      induction h using AddSubgroup.closure_induction with
      | mem f hf => exact AddSubgroup.subset_closure fun x y ↦ by simp [hf x.1 y.1]
      | zero => simp
      | add f g _ _ hf hg => rw [LinearMap.add_comp, LinearMap.comp_add]; exact add_mem hf hg
      | neg f _ hf => rw [LinearMap.neg_comp, LinearMap.comp_neg]; exact neg_mem hf
    · have h := E.d_mem n
      generalize E.d n = f at h
      induction h using AddSubgroup.closure_induction with
      | mem f hf => exact AddSubgroup.subset_closure fun x y ↦ by simp [hf x.2 y.2]
      | zero => simp
      | add f g _ _ hf hg => rw [LinearMap.add_comp, LinearMap.comp_add]; exact add_mem hf hg
      | neg f _ hf => rw [LinearMap.neg_comp, LinearMap.comp_neg]; exact neg_mem hf
  d_d n x := by ext <;> simp [P.d_d, E.d_d, hb]

@[simp] lemma cone_d (P E : AlgComplex A) (b : ∀ n, P.K n →ₐ[A] E.K (n + 1))
    (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)) (n : ℕ) (x : P.K n) (y : E.K n) :
    (cone P E b hb).d n (x, y) = (P.d n x, b n x - E.d n y) :=
  Prod.ext (show P.d n x + 0 - 0 = _ by simp) (show 0 + b n x - E.d n y = _ by simp)

/-- cocycles of a cone -/
lemma cone_d_eq_zero_iff (P E : AlgComplex A) (b : ∀ n, P.K n →ₐ[A] E.K (n + 1))
    (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)) (n : ℕ) (x : P.K n) (y : E.K n) :
    (cone P E b hb).d n (x, y) = 0 ↔ P.d n x = 0 ∧ b n x = E.d n y := by
  rw [cone_d]
  exact Prod.mk_eq_zero.trans (and_congr_right fun _ ↦ sub_eq_zero)

variable (p : ℕ) [Fact p.Prime]

/-- Frobenius commutes with the differential. -/
lemma d_pow (L : AlgComplex A) (hp : (p : A) = 0) (n e : ℕ) (x : L.K n) :
    L.d n (x ^ p ^ e) = L.d n x ^ p ^ e :=
  map_pow_of_mem p (natCast_eq_zero p (A := A) hp) (L.d_mem n) e x

lemma exists_pow_eq_zero {B : Type u} [CommRing B] {x : B} (h : IsNilpotent x) :
    ∃ e, x ^ p ^ e = 0 :=
  let ⟨m, hm⟩ := h
  ⟨m, pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hm⟩

/-- **Closed gluing.** Let `P → S` and `P → E` be maps of complexes with common quotient `T`. If `S`
and `T` are exact, `P → S ×_T E` is onto with nil kernel and `S → T` is onto, then the cone of
`P → E` is exact up to Frobenius. -/
theorem frobExact_cone (hp : (p : A) = 0) (P E S T : AlgComplex A)
    (b : ∀ n, P.K n →ₐ[A] E.K (n + 1)) (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x))
    (a : ∀ n, P.K n →ₐ[A] S.K n) (ha : ∀ n x, a (n + 1) (P.d n x) = S.d n (a n x))
    (c : ∀ n, S.K n →ₐ[A] T.K (n + 1)) (hc : ∀ n x, c (n + 1) (S.d n x) = T.d (n + 1) (c n x))
    (c' : ∀ n, E.K n →ₐ[A] T.K n) (hc' : ∀ n x, c' (n + 1) (E.d n x) = T.d n (c' n x))
    (hsq : ∀ n x, c n (a n x) = c' (n + 1) (b n x))
    (hS : ∀ n s, S.d (n + 1) s = 0 → ∃ w, S.d n w = s)
    (hT : ∀ n t, T.d (n + 1) t = 0 → ∃ w, T.d n w = t) (hT0 : Subsingleton (T.K 0))
    (hcs : ∀ n, Function.Surjective (c n))
    (hmid : ∀ n s e, c n s = c' (n + 1) e → ∃ u, a n u = s ∧ b n u = e)
    (hnil : ∀ n u, a n u = 0 → b n u = 0 → IsNilpotent u) :
    (cone P E b hb).FrobExact p := by
  rintro n ⟨x, y⟩ hz
  obtain ⟨hx, hxy⟩ := (cone_d_eq_zero_iff ..).mp hz
  obtain ⟨w, hw⟩ := hS n (a (n + 1) x) (by rw [← ha, hx, map_zero])
  obtain ⟨v, hv⟩ := hT n (c n w - c' (n + 1) y) (by
    rw [map_sub, ← hc, hw, ← hc', ← hxy, hsq, sub_self])
  obtain ⟨w', hw', hw'y⟩ : ∃ w', S.d n w' = a (n + 1) x ∧ c n w' = c' (n + 1) y := by
    cases n with
    | zero =>
      refine ⟨w, hw, sub_eq_zero.mp ?_⟩
      rw [← hv, Subsingleton.elim v 0, map_zero]
    | succ m =>
      obtain ⟨v, rfl⟩ := hcs m v
      refine ⟨w - S.d m v, by rw [map_sub, S.d_d, sub_zero, hw], ?_⟩
      rw [map_sub, hc, hv, sub_sub_cancel]
  obtain ⟨u, rfl, rfl⟩ := hmid n w' y hw'y
  obtain ⟨e, he⟩ := exists_pow_eq_zero p (hnil (n + 1) (x - P.d n u)
    (by rw [map_sub, ha, hw', sub_self]) (by rw [map_sub, hxy, hb, sub_self]))
  rw [sub_pow_p p (natCast_eq_zero p (A := A) hp), ← P.d_pow p hp, sub_eq_zero] at he
  refine ⟨e, (u ^ p ^ e, 0), ?_⟩
  rw [cone_d, map_zero, sub_zero, map_pow (b n), ← he]
  rfl

omit [Fact p.Prime] in
/-- If the cone is exact up to Frobenius, cocycles of `E` come from `P` up to Frobenius. -/
theorem FrobExact.surj {P E : AlgComplex A} {b : ∀ n, P.K n →ₐ[A] E.K (n + 1)}
    {hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)} (h : (cone P E b hb).FrobExact p)
    (n : ℕ) (hp0 : p ≠ 0) (y : E.K (n + 1)) (hy : E.d (n + 1) y = 0) :
    ∃ (e : ℕ) (x : P.K n) (y' : E.K n), P.d n x = 0 ∧ b n x - E.d n y' = y ^ p ^ e := by
  obtain ⟨e, ⟨x, y'⟩, h⟩ := h n (0, y)
    ((cone_d_eq_zero_iff ..).mpr ⟨map_zero _, by rw [map_zero, hy]⟩)
  rw [cone_d] at h
  refine ⟨e, x, y', (congrArg Prod.fst h).trans ?_, congrArg Prod.snd h⟩
  exact zero_pow (pow_ne_zero _ hp0)

/-- Passage to perfections: a complex of perfect algebras that is `p`-radical over a complex exact
up to Frobenius is exact. -/
theorem exact_of_isPRadical {A' : Type u} [CommRing A'] (hp : (p : A) = 0) (hp' : (p : A') = 0)
    (L : AlgComplex A) (L' : AlgComplex A') (ι : ∀ n, L.K n →+* L'.K n)
    (hι : ∀ n x, ι (n + 1) (L.d n x) = L'.d n (ι n x))
    (hrad : ∀ n z, ∃ (k : ℕ) (x : L.K n), ι n x = z ^ p ^ k)
    (hker : ∀ n x, ι n x = 0 → IsNilpotent x)
    (hperf : ∀ n, Function.Bijective fun x : L'.K n ↦ x ^ p) (h : L.FrobExact p) (n : ℕ) :
    Function.Exact (L'.d n) (L'.d (n + 1)) := by
  have hpow (n e : ℕ) : Function.Bijective fun x : L'.K n ↦ x ^ p ^ e := by
    induction e with
    | zero => simp only [pow_zero, pow_one]; exact Function.bijective_id
    | succ e ih => simp only [pow_succ, pow_mul]; exact (hperf n).comp ih
  intro z
  refine ⟨fun hz ↦ ?_, by rintro ⟨x, rfl⟩; exact L'.d_d n x⟩
  obtain ⟨k, x, hx⟩ := hrad _ z
  obtain ⟨m, hm⟩ := exists_pow_eq_zero p (hker _ (L.d (n + 1) x) (by
    rw [hι, hx, L'.d_pow p hp', hz, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]))
  obtain ⟨e, y, hy⟩ := h n (x ^ p ^ m) (by rw [L.d_pow p hp, hm])
  obtain ⟨w, hw⟩ := (hpow n (k + m + e)).2 (ι n y)
  refine ⟨w, (hpow _ (k + m + e)).1 ?_⟩
  change L'.d n w ^ p ^ (k + m + e) = z ^ p ^ (k + m + e)
  rw [← L'.d_pow p hp', show w ^ p ^ (k + m + e) = ι n y from hw, ← hι, hy, map_pow, map_pow, hx]
  simp only [← pow_mul, pow_add]

end TauCeti.AlgComplex

#print axioms TauCeti.AlgComplex.frobExact_cone
#print axioms TauCeti.AlgComplex.exact_of_isPRadical
