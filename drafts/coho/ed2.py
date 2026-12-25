s=open('Alg3.lean').read()
a=s.index("/-- terms of `L / I L` shifted -/")
b=s.index("/-- the quotient map -/")
new='''lemma lTensor_mem_intSpan {B C : Type*} [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (R : Type*) [CommRing R] [Algebra A R] {f : B →ₗ[A] C} (h : f ∈ NonUnitalAlgHom.intSpan A B C) :
    f.lTensor R ∈ NonUnitalAlgHom.intSpan A (R ⊗[A] B) (R ⊗[A] C) := by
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

'''
s=s[:a]+new+s[b:]
s=s.replace('''lemma mem_of_baseChange_quotMk (n : ℕ) (x : V ⊗[A] L.K n)
    (hx :''','''lemma mem_of_baseChange_quotMk (n : ℕ) (x : V ⊗[A] L.K n)
    (hx :''').replace('''(L.quotMk_surjective I n) x).mp hx
''','''(L.quotMk_surjective I n) x).mp hx
  clear hx
''')
s=s.replace('''    refine Prod.ext ?_ ?_
    · convert h₁ using 1 <;> (first | induction a | induction b) <;> simp_all [π₁]
    · convert h₂ using 1 <;> (first | induction a | induction b) <;> simp_all [π₂]
''','''    have k₁ (a) : (TensorProduct.prodRight A A V (L.K n) ((L.quotShift I).K n) a).1 = π₁ n a := by
      induction a with
      | tmul v x => rfl
      | add a b ha hb => simp only [map_add, Prod.fst_add, ha, hb]
    have k₂ (a) : (TensorProduct.prodRight A A V (L.K n) ((L.quotShift I).K n) a).2 = π₂ n a := by
      induction a with
      | tmul v x => rfl
      | add a b ha hb => simp only [map_add, Prod.snd_add, ha, hb]
    exact Prod.ext ((k₁ a).trans (h₁.trans (k₁ b).symm)) ((k₂ a).trans (h₂.trans (k₂ b).symm))
''')
open('Alg3.lean','w').write(s)
