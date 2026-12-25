module
public import Mathlib
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import TauCeti.RingTheory.AlgComplex.FrobeniusExact
@[expose] public section

universe u v w

open TensorProduct Function

namespace TauCeti.AlgComplex

variable {A : Type u} [CommRing A]

/-- The cone of a map of complexes. `E` is indexed so that `E.K (n + 1)` is the target of
`P.K n`. -/
def cone (P : AlgComplex.{u, v} A) (E : AlgComplex.{u, w} A) (b : ∀ n, P.K n →ₐ[A] E.K (n + 1))
    (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)) : AlgComplex.{u, max v w} A where
  K n := P.K n × E.K n
  d n := LinearMap.inl A _ _ ∘ₗ P.d n ∘ₗ LinearMap.fst A _ _ +
    LinearMap.inr A _ _ ∘ₗ ((b n).toLinearMap ∘ₗ LinearMap.fst A _ _) -
    LinearMap.inr A _ _ ∘ₗ E.d n ∘ₗ LinearMap.snd A _ _
  d_mem n := by
    have h1 : LinearMap.inl A (P.K (n+1)) (E.K (n+1)) ∈ NonUnitalAlgHom.intSpan A _ _ :=
      NonUnitalAlgHom.mem_intSpan_of_map_mul fun x y ↦ by simp
    have h2 : LinearMap.inr A (P.K (n+1)) (E.K (n+1)) ∈ NonUnitalAlgHom.intSpan A _ _ :=
      NonUnitalAlgHom.mem_intSpan_of_map_mul fun x y ↦ by simp
    have h3 : LinearMap.fst A (P.K n) (E.K n) ∈ NonUnitalAlgHom.intSpan A _ _ :=
      NonUnitalAlgHom.mem_intSpan_of_map_mul fun x y ↦ by simp
    have h4 : LinearMap.snd A (P.K n) (E.K n) ∈ NonUnitalAlgHom.intSpan A _ _ :=
      NonUnitalAlgHom.mem_intSpan_of_map_mul fun x y ↦ by simp
    open NonUnitalAlgHom in
    exact sub_mem (add_mem (comp_mem_intSpan h1 (comp_mem_intSpan (P.d_mem n) h3))
      (comp_mem_intSpan h2 (comp_mem_intSpan (b n).toLinearMap_mem_intSpan h3)))
      (comp_mem_intSpan h2 (comp_mem_intSpan (E.d_mem n) h4))
  d_d n x := by ext <;> simp [P.d_d, E.d_d, hb]

@[simp] lemma cone_d (P : AlgComplex.{u, v} A) (E : AlgComplex.{u, w} A) (b : ∀ n, P.K n →ₐ[A] E.K (n + 1))
    (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)) (n : ℕ) (x : P.K n) (y : E.K n) :
    (cone P E b hb).d n (x, y) = (P.d n x, b n x - E.d n y) :=
  Prod.ext (show P.d n x + 0 - 0 = _ by simp) (show 0 + b n x - E.d n y = _ by simp)

/-! ### The quotient by an ideal of the base, shifted by one -/

/-- the ideal `I L` in degree `n` -/
abbrev idealK (L : AlgComplex.{u, v} A) (I : Ideal A) (n : ℕ) : Ideal (L.K n) :=
  I.map (algebraMap A (L.K n))

lemma d_mem_idealK (L : AlgComplex.{u, v} A) (I : Ideal A) (n : ℕ) {x : L.K n}
    (hx : x ∈ L.idealK I n) : L.d n x ∈ L.idealK I (n + 1) := by
  rw [← SetLike.mem_coe, ← Submodule.coe_restrictScalars A, SetLike.mem_coe,
    ← Ideal.smul_top_eq_map] at hx ⊢
  exact Submodule.smul_mono le_rfl le_top (Submodule.map_smul'' I ⊤ (L.d n) ▸
    Submodule.mem_map_of_mem hx)

lemma lTensor_mem_intSpan {B C : Type*} [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (R : Type*) [CommRing R] [Algebra A R] {f : B →ₗ[A] C} (h : f ∈ NonUnitalAlgHom.intSpan A B C) :
    f.lTensor R ∈ NonUnitalAlgHom.intSpan A (R ⊗[A] B) (R ⊗[A] C) := by
  have h' : NonUnitalAlgHom.intSpan A B C ≤
      (NonUnitalAlgHom.intSpan A (R ⊗[A] B) (R ⊗[A] C)).comap
        (LinearMap.lTensorHom R).toAddMonoidHom := by
    refine NonUnitalAlgHom.intSpan_le.2 fun f ↦ NonUnitalAlgHom.mem_intSpan_of_map_mul fun x y ↦ ?_
    change f.toLinearMap.lTensor R (x * y) = f.toLinearMap.lTensor R x * f.toLinearMap.lTensor R y
    induction x with
    | tmul s a =>
      induction y with
      | tmul t b => simp
      | add y y' h h' => simp only [mul_add, map_add, h, h']
    | add x x' h h' => simp only [add_mul, map_add, h, h']
  exact h' h

/-- `R ⊗ L` as a complex of `A`-algebras -/
def lTensor (L : AlgComplex.{u, v} A) (R : Type w) [CommRing R] [Algebra A R] :
    AlgComplex.{u, max w v} A where
  K n := R ⊗[A] L.K n
  d n := (L.d n).lTensor R
  d_mem n := lTensor_mem_intSpan R (L.d_mem n)
  d_d n x := by rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, d_comp_d]; simp

/-- terms of the shift -/
def SK (L : AlgComplex.{u, v} A) : ℕ → Type v
  | 0 => PUnit
  | n + 1 => L.K n

instance (L : AlgComplex.{u, v} A) : ∀ n, CommRing (L.SK n)
  | 0 => inferInstanceAs (CommRing PUnit)
  | n + 1 => inferInstanceAs (CommRing (L.K n))

instance (L : AlgComplex.{u, v} A) : ∀ n, Algebra A (L.SK n)
  | 0 => inferInstanceAs (Algebra A PUnit)
  | n + 1 => inferInstanceAs (Algebra A (L.K n))

/-- `L` with `L.K n` in degree `n + 1` and `0` in degree `0` -/
def shift (L : AlgComplex.{u, v} A) : AlgComplex.{u, v} A where
  K := L.SK
  d
    | 0 => 0
    | n + 1 => L.d n
  d_mem
    | 0 => zero_mem _
    | n + 1 => L.d_mem n
  d_d
    | 0, _ => map_zero _
    | n + 1, x => L.d_d n x

/-- `0 → L / I L` with `L.K n / I` in degree `n + 1` -/
abbrev quotShift (L : AlgComplex.{u, v} A) (I : Ideal A) : AlgComplex.{u, max u v} A :=
  (L.lTensor (A ⧸ I)).shift

/-- the quotient map -/
def quotMk (L : AlgComplex.{u, v} A) (I : Ideal A) (n : ℕ) :
    L.K n →ₐ[A] (L.quotShift I).K (n + 1) :=
  (Algebra.TensorProduct.includeRight : L.K n →ₐ[A] (A ⧸ I) ⊗[A] L.K n)

lemma quotMk_surjective (L : AlgComplex.{u, v} A) (I : Ideal A) (n : ℕ) :
    Surjective (L.quotMk I n) := by
  intro y
  change (A ⧸ I) ⊗[A] L.K n at y
  change ∃ x : L.K n, (1 : A ⧸ I) ⊗ₜ[A] x = y
  induction y with
  | tmul a x =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a • x, ?_⟩
    rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
    rfl
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, tmul_add _ _ _⟩

lemma quotMk_eq_zero (L : AlgComplex.{u, v} A) (I : Ideal A) (n : ℕ) (x : L.K n) :
    L.quotMk I n x = 0 ↔ x ∈ L.idealK I n := by
  change (1 : A ⧸ I) ⊗ₜ[A] x = 0 ↔ _
  rw [← SetLike.mem_coe, ← Submodule.coe_restrictScalars A, SetLike.mem_coe,
    ← Ideal.smul_top_eq_map, ← (TensorProduct.quotTensorEquivQuotSMul (L.K n) I).map_eq_zero_iff]
  have : TensorProduct.quotTensorEquivQuotSMul (L.K n) I ((1 : A ⧸ I) ⊗ₜ[A] x) =
      Submodule.Quotient.mk x := by
    simp
  rw [this, Submodule.Quotient.mk_eq_zero]

lemma quotMk_d (L : AlgComplex.{u, v} A) (I : Ideal A) (n : ℕ) (x : L.K n) :
    L.quotMk I (n + 1) (L.d n x) = (L.quotShift I).d (n + 1) (L.quotMk I n x) := rfl

/-- the cone of `L → L / I L` -/
abbrev quotCone (L : AlgComplex.{u, v} A) (I : Ideal A) : AlgComplex.{u, max u v} A :=
  cone L (L.quotShift I) (L.quotMk I) (L.quotMk_d I)

section BaseChange
variable (L : AlgComplex.{u, v} A) (I : Ideal A) (V : Type u) [CommRing V] [Algebra A V]

/-- `V ⊗ L → V ⊗ (L / I L)` has kernel in `I (V ⊗ L)` -/
lemma mem_of_baseChange_quotMk (n : ℕ) (x : V ⊗[A] L.K n)
    (hx : (L.quotMk I n).toLinearMap.baseChange V x = 0) :
    x ∈ I.map (algebraMap A (V ⊗[A] L.K n)) := by
  have hex : Function.Exact ((L.idealK I n).restrictScalars A).subtype
      (L.quotMk I n).toLinearMap := fun y ↦ by
    rw [AlgHom.toLinearMap_apply, quotMk_eq_zero]; simp
  obtain ⟨y, rfl⟩ := (lTensor_exact V hex (L.quotMk_surjective I n) x).mp hx
  clear hx
  rw [← SetLike.mem_coe, ← Submodule.coe_restrictScalars A, SetLike.mem_coe]
  induction y with
  | tmul v y =>
    obtain ⟨y, hy⟩ := y
    rw [LinearMap.lTensor_tmul]
    change v ⊗ₜ y ∈ _
    rw [← Ideal.smul_top_eq_map] at hy
    induction hy using Submodule.smul_induction_on' with
    | smul i hi m _ =>
      rw [tmul_smul, ← Ideal.smul_top_eq_map]
      exact Submodule.smul_mem_smul hi trivial
    | add a _ b _ ha hb => rw [tmul_add]; exact add_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

variable {L I V} {p : ℕ} [Fact p.Prime]

/-- If the ideal `I (V ⊗ L)` is exact up to Frobenius, so is `V ⊗` the cone. -/
lemma frobExact_baseChange_quotCone (hp : (p : A) = 0)
    (h : ∀ n (x : V ⊗[A] L.K (n + 1)), x ∈ I.map (algebraMap A (V ⊗[A] L.K (n + 1))) →
      (L.baseChange V).d (n + 1) x = 0 → ∃ (e : ℕ) (u : V ⊗[A] L.K n),
        u ∈ I.map (algebraMap A (V ⊗[A] L.K n)) ∧ (L.baseChange V).d n u = x ^ p ^ e) :
    ((L.quotCone I).baseChange V).FrobExact p := by
  rw [frobExact_iff]
  intro n z hz
  let π₁ (n : ℕ) : V ⊗[A] (L.quotCone I).K n →ₐ[V] V ⊗[A] L.K n :=
    Algebra.TensorProduct.map (AlgHom.id V V) (AlgHom.fst A (L.K n) ((L.quotShift I).K n))
  let π₂ (n : ℕ) : V ⊗[A] (L.quotCone I).K n →ₐ[V] V ⊗[A] (L.quotShift I).K n :=
    Algebra.TensorProduct.map (AlgHom.id V V) (AlgHom.snd A (L.K n) ((L.quotShift I).K n))
  let q (n : ℕ) : V ⊗[A] L.K n →ₐ[V] V ⊗[A] (L.quotShift I).K (n + 1) :=
    Algebra.TensorProduct.map (AlgHom.id V V) (L.quotMk I n)
  have hinj (n : ℕ) (a b : V ⊗[A] (L.quotCone I).K n) (h₁ : π₁ n a = π₁ n b)
      (h₂ : π₂ n a = π₂ n b) : a = b := by
    apply (TensorProduct.prodRight A A V (L.K n) ((L.quotShift I).K n)).injective
    have k₁ (a) : (TensorProduct.prodRight A A V (L.K n) ((L.quotShift I).K n) a).1 = π₁ n a := by
      induction a with
      | tmul v x => rfl
      | add a b ha hb => rw [map_add, Prod.fst_add, ha, hb]; exact (map_add (π₁ n) a b).symm
    have k₂ (a) : (TensorProduct.prodRight A A V (L.K n) ((L.quotShift I).K n) a).2 = π₂ n a := by
      induction a with
      | tmul v x => rfl
      | add a b ha hb => rw [map_add, Prod.snd_add, ha, hb]; exact (map_add (π₂ n) a b).symm
    exact Prod.ext ((k₁ a).trans (h₁.trans (k₁ b).symm)) ((k₂ a).trans (h₂.trans (k₂ b).symm))
  have hd₁ (n : ℕ) (a : V ⊗[A] (L.quotCone I).K n) :
      π₁ (n + 1) (((L.quotCone I).baseChange V).d n a) = (L.baseChange V).d n (π₁ n a) := by
    induction a with
    | tmul v x =>
      obtain ⟨x, y⟩ := x
      exact congrArg (v ⊗ₜ[A] ·) (congrArg Prod.fst (cone_d L _ _ (L.quotMk_d I) n x y))
    | add a b ha hb => simp only [map_add, ha, hb]
  have hd₂ (n : ℕ) (a : V ⊗[A] (L.quotCone I).K n) :
      π₂ (n + 1) (((L.quotCone I).baseChange V).d n a) =
        q n (π₁ n a) - ((L.quotShift I).baseChange V).d n (π₂ n a) := by
    induction a with
    | tmul v x =>
      obtain ⟨x, y⟩ := x
      exact (congrArg (v ⊗ₜ[A] ·) (congrArg Prod.snd (cone_d L _ _ (L.quotMk_d I) n x y))).trans
        (tmul_sub _ _ _)
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  have hq (n : ℕ) (a : V ⊗[A] L.K n) :
      q (n + 1) ((L.baseChange V).d n a) = ((L.quotShift I).baseChange V).d (n + 1) (q n a) := by
    induction a with
    | tmul v x => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  obtain ⟨y, hy⟩ : ∃ y, q n y = π₂ (n + 1) z := by
    have : Surjective (q n) := Algebra.TensorProduct.map_surjective _ _ surjective_id
      (L.quotMk_surjective I n)
    exact this _
  have h₁ : (L.baseChange V).d (n + 1) (π₁ (n + 1) z) = 0 := by rw [← hd₁, hz, map_zero]
  have h₂ : q (n + 1) (π₁ (n + 1) z) = q (n + 1) ((L.baseChange V).d n y) := by
    rw [hq, hy, ← sub_eq_zero, ← hd₂, hz, map_zero]
  obtain ⟨e, u, hu, hue⟩ := h n (π₁ (n + 1) z - (L.baseChange V).d n y)
    (mem_of_baseChange_quotMk L I V _ _ (by
      have : q (n + 1) (π₁ (n + 1) z - (L.baseChange V).d n y) = 0 := by rw [map_sub, h₂, sub_self]
      exact this)) (by rw [map_sub, h₁, d_d, sub_self])
  have hpV : (p : V) = 0 := by simpa using congrArg (algebraMap A V) hp
  have hpK (n) : (p : V ⊗[A] L.K n) = 0 := by simpa using congrArg (algebraMap V (V ⊗[A] L.K n)) hpV
  have hqu : q n u = 0 := by
    have : I.map (algebraMap A (V ⊗[A] L.K n)) ≤ RingHom.ker (q n).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro i hi
      have hi0 : L.quotMk I n (algebraMap A _ i) = 0 :=
        (quotMk_eq_zero ..).mpr (Ideal.mem_map_of_mem _ hi)
      change q n (algebraMap A _ i) = 0
      have : algebraMap A (V ⊗[A] L.K n) i = 1 ⊗ₜ algebraMap A _ i := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, tmul_smul]; rfl
      rw [this]
      simp [q, hi0]
    exact this hu
  let j : V ⊗[A] L.K n →ₗ[V] V ⊗[A] (L.quotCone I).K n :=
    (LinearMap.inl A (L.K n) ((L.quotShift I).K n)).baseChange V
  have hi₁ (a : V ⊗[A] L.K n) : π₁ n (j a) = a := by
    induction a with
    | tmul v x => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hi₂ (a : V ⊗[A] L.K n) : π₂ n (j a) = 0 := by
    induction a with
    | tmul v x => exact tmul_zero _ _
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  refine ⟨e, j (u + y ^ p ^ e), ?_⟩
  apply hinj
  · rw [hd₁, hi₁, map_add, hue, (L.baseChange V).d_pow hpV, map_pow]
    have := iterate_map_add (powRingHom _ p (hpK (n + 1))) e
      (π₁ (n + 1) z - (L.baseChange V).d n y) ((L.baseChange V).d n y)
    rw [sub_add_cancel, iterate_powRingHom, iterate_powRingHom, iterate_powRingHom] at this
    exact this.symm
  · rw [hd₂, hi₁, hi₂, map_zero, sub_zero, map_add, hqu, zero_add, map_pow, hy, map_pow]

end BaseChange

variable {p : ℕ} [Fact p.Prime]

/-- **Main algebraic statement.** -/
theorem exists_mem_d_eq_pow (hp : (p : A) = 0) (L : AlgComplex.{u, v} A) [Subsingleton (L.K 0)]
    (I : Ideal A)
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra A V],
      I.map (algebraMap A V) ≠ ⊥ → ∃ (S : AlgComplex.{u, v} V)
        (a : ∀ n, V ⊗[A] L.K n →ₐ[V] S.K n) (s : ∀ n, S.K (n + 1) →ₗ[V] S.K n),
        (∀ n x, a (n + 1) ((L.baseChange V).d n x) = S.d n (a n x)) ∧
        (∀ n, Surjective (a n)) ∧
        (∀ n x, S.d n (s n x) + s (n + 1) (S.d (n + 1) x) = x) ∧
        ∀ n x, x ∈ I.map (algebraMap A (V ⊗[A] L.K n)) → a n x = 0 → IsNilpotent x)
    (n : ℕ) (x : L.K (n + 1)) (hx : x ∈ I.map (algebraMap A (L.K (n + 1))))
    (hdx : L.d (n + 1) x = 0) :
    ∃ (e : ℕ) (u : L.K n), u ∈ I.map (algebraMap A (L.K n)) ∧ L.d n u = x ^ p ^ e := by
  have hval : (L.quotCone I).ValExact p := by
    rw [valExact_iff]
    intro V _ _ _ _
    apply frobExact_baseChange_quotCone hp
    intro n x hx hdx
    by_cases hI : I.map (algebraMap A V) = ⊥
    · refine ⟨0, 0, zero_mem _, ?_⟩
      have : I.map (algebraMap A (V ⊗[A] L.K (n + 1))) = ⊥ := by
        rw [IsScalarTower.algebraMap_eq A V, ← Ideal.map_map, hI, Ideal.map_bot]
      rw [this, Ideal.mem_bot] at hx
      simp [hx]
    obtain ⟨S, a, s, had, ha, hs, hnil⟩ := h V hI
    have hmap (n) : (I.map (algebraMap A (V ⊗[A] L.K n))).map (a n).toRingHom =
        (I.map (algebraMap A V)).map (algebraMap V (S.K n)) := by
      rw [IsScalarTower.algebraMap_eq A V (V ⊗[A] L.K n), ← Ideal.map_map]
      refine (Ideal.map_map (algebraMap V (V ⊗[A] L.K n)) (a n).toRingHom).trans ?_
      congr 1
      exact (a n).comp_algebraMap
    have hax : a (n + 1) x ∈ (I.map (algebraMap A V)).map (algebraMap V (S.K (n + 1))) :=
      hmap _ ▸ Ideal.mem_map_of_mem (a (n + 1)).toRingHom hx
    have hsx : s n (a (n + 1) x) ∈ (I.map (algebraMap A V)).map (algebraMap V (S.K n)) := by
      rw [← SetLike.mem_coe, ← Submodule.coe_restrictScalars V, SetLike.mem_coe,
        ← Ideal.smul_top_eq_map] at hax ⊢
      exact Submodule.smul_mono le_rfl le_top (Submodule.map_smul'' _ ⊤ (s n) ▸
        Submodule.mem_map_of_mem hax)
    rw [← hmap, Ideal.mem_map_iff_of_surjective (a n).toRingHom (ha n)] at hsx
    obtain ⟨u, hu, hus⟩ := hsx
    change a n u = _ at hus
    have hpV : (p : V) = 0 := by simpa using congrArg (algebraMap A V) hp
    have hdu : (L.baseChange V).d n u ∈ I.map (algebraMap A (V ⊗[A] L.K (n + 1))) := by
      rw [IsScalarTower.algebraMap_eq A V, ← Ideal.map_map] at hu ⊢
      exact (L.baseChange V).d_mem_idealK _ _ hu
    have hau : a (n + 1) (x - (L.baseChange V).d n u) = 0 := by
      have := hs n (a (n + 1) x)
      rw [← had, hdx, map_zero, map_zero, add_zero] at this
      rw [map_sub, had, hus, sub_eq_zero, this]
    obtain ⟨e, he⟩ := exists_d_pow_eq_pow_of_isNilpotent (L := L.baseChange V) hpV
      (hnil _ _ (sub_mem hx hdu) hau)
    exact ⟨e, u ^ p ^ e, Ideal.pow_mem_of_mem _ hu _ (pow_pos (Fact.out : p.Prime).pos _), he⟩
  have : Subsingleton ((L.quotCone I).K 0) :=
    inferInstanceAs (Subsingleton (L.K 0 × PUnit))
  obtain ⟨e, ⟨u, w⟩, hw⟩ := frobExact_iff.1 (hval.frobExact hp this) n (x, 0) (by
    rw [cone_d, hdx, map_zero, sub_zero, (quotMk_eq_zero ..).mpr hx]; rfl)
  rw [cone_d] at hw
  have hw₁ : L.d n u = x ^ p ^ e := congrArg Prod.fst hw
  have hw₂ : L.quotMk I n u = (L.quotShift I).d n w := by
    have : L.quotMk I n u - (L.quotShift I).d n w = 0 ^ p ^ e := congrArg Prod.snd hw
    rwa [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), sub_eq_zero] at this
  cases n with
  | zero => exact ⟨e, u, (quotMk_eq_zero ..).mp hw₂, hw₁⟩
  | succ m =>
    obtain ⟨v, rfl⟩ := L.quotMk_surjective I m w
    refine ⟨e, u - L.d m v, (quotMk_eq_zero ..).mp ?_, by rw [map_sub, d_d, sub_zero, hw₁]⟩
    rw [map_sub, hw₂, quotMk_d, sub_self]

/-- Passage to perfections, for the subcomplex of ideals `J`. -/
theorem exists_mem_d_eq {A' : Type u} [CommRing A'] (hp : (p : A) = 0) (hp' : (p : A') = 0)
    (L : AlgComplex.{u, v} A) (L' : AlgComplex.{u, v} A') (ι : ∀ n, L.K n →+* L'.K n)
    (hι : ∀ n x, ι (n + 1) (L.d n x) = L'.d n (ι n x)) (hrad : ∀ n, IsPRadical (ι n) p)
    (hperf : ∀ n, Bijective fun x : L'.K n ↦ x ^ p) (I : Ideal A) (J : ∀ n, Ideal (L'.K n))
    (hJ : ∀ n, (J n).IsRadical) (hIJ : ∀ n, (J n).comap (ι n) = (I.map (algebraMap A (L.K n))).radical)
    (h : ∀ (n : ℕ) (x : L.K (n + 1)), x ∈ I.map (algebraMap A (L.K (n + 1))) → L.d (n + 1) x = 0 →
      ∃ (e : ℕ) (u : L.K n), u ∈ I.map (algebraMap A (L.K n)) ∧ L.d n u = x ^ p ^ e)
    (n : ℕ) (z : L'.K (n + 1)) (hz : z ∈ J (n + 1)) (hdz : L'.d (n + 1) z = 0) :
    ∃ y ∈ J n, L'.d n y = z := by
  have hpow (n e : ℕ) : Bijective fun x : L'.K n ↦ x ^ p ^ e := by
    induction e with
    | zero => simp only [pow_zero, pow_one]; exact bijective_id
    | succ e ih => simp only [pow_succ, pow_mul]; exact (hperf n).comp ih
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hle {m : ℕ} : m ≤ p ^ m := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨k, x, hx⟩ := (hrad (n + 1)).pow_mem' z
  obtain ⟨m, hm⟩ : ∃ m, L.d (n + 1) x ^ p ^ m = 0 := by
    have : L.d (n + 1) x ∈ RingHom.ker (ι (n + 2)) := by
      rw [RingHom.mem_ker, hι, hx, L'.d_pow hp', hdz, zero_pow (pow_pos hp0 _).ne']
    obtain ⟨m, hm⟩ := mem_pNilradical.mp ((hrad (n + 2)).ker_le' this)
    exact ⟨m, hm⟩
  obtain ⟨l, hl⟩ : x ∈ (I.map (algebraMap A (L.K (n + 1)))).radical := by
    rw [← hIJ, Ideal.mem_comap, hx]
    exact Ideal.pow_mem_of_mem _ hz _ (pow_pos hp0 _)
  have hxI : x ^ p ^ (l + m) ∈ I.map (algebraMap A (L.K (n + 1))) :=
    Ideal.pow_mem_of_pow_mem _ hl (hle.trans (Nat.pow_le_pow_right hp0 (Nat.le_add_right l m)))
  obtain ⟨e, u, hu, hue⟩ := h n (x ^ p ^ (l + m)) hxI (by
    rw [L.d_pow hp, Nat.pow_add p l m, mul_comm, pow_mul, hm, zero_pow (pow_pos hp0 _).ne'])
  obtain ⟨y, hy⟩ := (hpow n (k + (l + m) + e)).2 (ι n u)
  change y ^ _ = _ at hy
  refine ⟨y, hJ n ⟨p ^ (k + (l + m) + e), ?_⟩, (hpow _ (k + (l + m) + e)).1 ?_⟩
  · rw [hy, ← Ideal.mem_comap, hIJ]
    exact Ideal.le_radical hu
  · change L'.d n y ^ _ = z ^ _
    rw [← L'.d_pow hp', hy, ← hι, hue, map_pow, map_pow, hx, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_add, add_assoc k]

end TauCeti.AlgComplex

#print axioms TauCeti.AlgComplex.exists_mem_d_eq_pow
#print axioms TauCeti.AlgComplex.exists_mem_d_eq
