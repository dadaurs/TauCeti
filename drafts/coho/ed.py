s=open('Alg3.lean').read()
a=s.index("lemma d_mem_idealK")
b=s.index("section BaseChange")
new='''lemma d_mem_idealK (L : AlgComplex.{u, v} A) (I : Ideal A) (n : ℕ) {x : L.K n}
    (hx : x ∈ L.idealK I n) : L.d n x ∈ L.idealK I (n + 1) := by
  rw [← SetLike.mem_coe, ← Submodule.coe_restrictScalars A, SetLike.mem_coe,
    ← Ideal.smul_top_eq_map] at hx ⊢
  exact Submodule.smul_mono le_rfl le_top (Submodule.map_smul'' I ⊤ (L.d n) ▸
    Submodule.mem_map_of_mem hx)

/-- terms of `L / I L` shifted -/
def QK (L : AlgComplex.{u, v} A) (I : Ideal A) : ℕ → Type (max u v)
  | 0 => PUnit
  | n + 1 => (A ⧸ I) ⊗[A] L.K n

instance (L : AlgComplex.{u, v} A) (I : Ideal A) : ∀ n, CommRing (L.QK I n)
  | 0 => inferInstanceAs (CommRing PUnit)
  | n + 1 => inferInstanceAs (CommRing ((A ⧸ I) ⊗[A] L.K n))

instance (L : AlgComplex.{u, v} A) (I : Ideal A) : ∀ n, Algebra A (L.QK I n)
  | 0 => inferInstanceAs (Algebra A PUnit)
  | n + 1 => inferInstanceAs (Algebra A ((A ⧸ I) ⊗[A] L.K n))

/-- `0 → L / I L` with `L.K n / I` in degree `n + 1` -/
def quotShift (L : AlgComplex.{u, v} A) (I : Ideal A) : AlgComplex.{u, max u v} A where
  K := L.QK I
  d
    | 0 => 0
    | n + 1 => (L.d n).lTensor (A ⧸ I)
  d_mem
    | 0 => zero_mem _
    | n + 1 => by
      have h := L.d_mem n
      generalize L.d n = f at h
      change f.lTensor (A ⧸ I) ∈ NonUnitalAlgHom.intSpan A ((A ⧸ I) ⊗[A] L.K n) ((A ⧸ I) ⊗[A] L.K (n + 1))
      induction h using AddSubgroup.closure_induction with
      | mem f hf =>
        obtain ⟨f, rfl⟩ := hf
        refine NonUnitalAlgHom.mem_intSpan_of_map_mul fun x y ↦ ?_
        induction x with
        | tmul s a =>
          induction y with
          | tmul t b => simp
          | add y y' h h' => simp only [mul_add, map_add, h, h']
        | add x x' h h' => simp only [add_mul, map_add, h, h']
      | zero => simp
      | add _ _ _ _ h h' => rw [LinearMap.lTensor_add]; exact add_mem h h'
      | neg _ _ h => rw [LinearMap.lTensor_neg]; exact neg_mem h
  d_d
    | 0, _ => map_zero _
    | n + 1, x => by
      change (L.d (n + 1)).lTensor (A ⧸ I) ((L.d n).lTensor (A ⧸ I) x) = 0
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, d_comp_d, LinearMap.lTensor_zero]
      rfl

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
    simpa using TensorProduct.quotTensorEquivQuotSMul_mk_tmul I (1 : A) x
  rw [this, Submodule.Quotient.mk_eq_zero]

lemma quotMk_d (L : AlgComplex.{u, v} A) (I : Ideal A) (n : ℕ) (x : L.K n) :
    L.quotMk I (n + 1) (L.d n x) = (L.quotShift I).d (n + 1) (L.quotMk I n x) := rfl

/-- the cone of `L → L / I L` -/
abbrev quotCone (L : AlgComplex.{u, v} A) (I : Ideal A) : AlgComplex.{u, max u v} A :=
  cone L (L.quotShift I) (L.quotMk I) (L.quotMk_d I)

'''
s=s[:a]+new+s[b:]
s=s.replace('''def cone (P E : AlgComplex.{u, v} A) (b''','''def cone (P : AlgComplex.{u, v} A) (E : AlgComplex.{u, w} A) (b''')
s=s.replace('''AlgComplex.{u, v} A where
  K n := P.K n × E.K n''','''AlgComplex.{u, max v w} A where
  K n := P.K n × E.K n''').replace("universe u v","universe u v w").replace('''lemma cone_d (P E : AlgComplex.{u, v} A)''','''lemma cone_d (P : AlgComplex.{u, v} A) (E : AlgComplex.{u, w} A)''')
s=s.replace('''/-- the ideal `I L` in''','''variable {A : Type u} [CommRing A]
/-- the ideal `I L` in''') if False else s
s=s.replace("rw [IsScalarTower.algebraMap_eq A V (V ⊗[A] L.K n), ← Ideal.map_map, Ideal.map_mapₐ]\n      sorry",
 "rw [IsScalarTower.algebraMap_eq A V (V ⊗[A] L.K n), ← Ideal.map_map, ← Ideal.map_coe (a n), Ideal.map_map]\n      congr 1\n      exact (a n).comp_algebraMap")
s=s.replace("    rw [← hmap, Ideal.mem_map_iff_of_surjective _ (ha n)] at hsx\n","    rw [← hmap, ← Ideal.map_coe, Ideal.mem_map_iff_of_surjective _ (ha n)] at hsx\n")
open('Alg3.lean','w').write(s)
