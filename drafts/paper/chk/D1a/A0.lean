/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


public import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Graded
public import TauCeti.RingTheory.Filtration.ReducedSubquotient
import TauCeti.LinearAlgebra.LinearIndependent.Sigma
import TauCeti.LinearAlgebra.LinearIndependent.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Families adapted to a filtration and to the adic filtration

Let `I` be a maximal ideal of a commutative ring `A`, and let `F` be an `I`-filtration of an
`A`-module `M` with `F.N 0 = M` and `F.N h = 0`, whose graded pieces are finite over the field
`A ⧸ I`. A family *adapted* to `F` consists of elements `y a j` of `F.N a` for `a < h`, as many as
the dimension of `F.N a ⧸ F.N (a + 1)`, and degrees `m a j` with `y a j ∈ I ^ m a j M`, such that
the symbols of the `y a j` in the `I`-adic graded module `I.AdicGraded M` are linearly independent
(`Ideal.Filtration.AdaptedFamily`).

Adapted families exist (`Ideal.Filtration.nonempty_adaptedFamily`). For an adapted family the
symbols with index `≥ a` are a basis of the span of the symbols of `F.N a`, and the classes of the
`y a j` are a basis of `F.N a ⧸ F.N (a + 1)`. So an adapted family relates the graded pieces of `F`
to the `I`-adic graded module, which does not depend on `F`.

The proofs rest on one observation: if the symbols of some `y j ∈ F.N a` are linearly independent
modulo those of `F.N (a + 1)`, and `x ∈ I ^ k M` has the class `∑ j, γ j • [y j]` in
`F.N a ⧸ F.N (a + 1)`, then `γ j = 0` for `m j < k`
(`Ideal.Filtration.eq_zero_of_lt_of_one_tmul_mk_eq_sum_smul`), and the symbol of `x` in degree `k`
is the sum of the `γ j • σ (y j)` with `m j = k`, modulo the symbols of `F.N (a + 1)`
(`Ideal.Filtration.adicSymbol_sub_sum_smul_mem_adicSymbolSpan`).

## Main definitions

* `Ideal.Filtration.AdaptedFamily`: families adapted to the first `h` steps of a filtration.
* `Ideal.Filtration.AdaptedFamily.basis`: the basis of a graded piece given by an adapted family.
* `Ideal.Filtration.AdaptedFamily.symbolBasis`: the basis of the `I`-adic graded module.
* `Ideal.Filtration.AdaptedFamily.map`: the image of an adapted family under an isomorphism.

## Main results

* `Ideal.Filtration.nonempty_adaptedFamily`: existence of adapted families.
* `Ideal.Filtration.AdaptedFamily.adicSymbolSpan_le`: the symbols of `F.N a` are spanned by those of
  the members of an adapted family in the steps from `a` on.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 8.8.
-/

public section

open Module TauCeti TensorProduct

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]

/-! ### Symbols of linear combinations -/

section Combination

variable {ι : Type*} [Fintype ι] {y : ι → M} {d : ι → ℕ}
  (hy : ∀ i, y i ∈ (I.stableFiltration (⊤ : Submodule A M)).N (d i))

include hy in
/-- A linear combination of elements `y i ∈ I ^ d i M` whose coefficients with `d i < k` vanish lies
in `I ^ k M`. -/
private theorem sum_smul_mem_stableFiltration {k : ℕ} {c : ι → A} (hc : ∀ i, d i < k → c i = 0) :
    ∑ i, c i • y i ∈ (I.stableFiltration (⊤ : Submodule A M)).N k := by
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain h | h := lt_or_ge (d i) k
  · simp [hc i h]
  · exact Submodule.smul_mem _ _ ((I.stableFiltration ⊤).antitone h (hy i))

/-- The symbol in degree `k` of such a linear combination is the combination of the symbols of the
`y i` with `d i = k`. -/
private theorem adicSymbol_sum_smul {k : ℕ} {c : ι → A} (hc : ∀ i, d i < k → c i = 0) :
    I.adicSymbol k ⟨∑ i, c i • y i, sum_smul_mem_stableFiltration hy hc⟩ =
      ∑ i, (if d i = k then Ideal.Quotient.mk I (c i) else 0) • I.adicSymbol (d i) ⟨y i, hy i⟩ := by
  have hmem i : c i • y i ∈ (I.stableFiltration (⊤ : Submodule A M)).N k := by
    obtain h | h := lt_or_ge (d i) k
    · simp [hc i h]
    · exact Submodule.smul_mem _ _ ((I.stableFiltration ⊤).antitone h (hy i))
  have hsum : (⟨∑ i, c i • y i, sum_smul_mem_stableFiltration hy hc⟩ :
      (I.stableFiltration (⊤ : Submodule A M)).N k) = ∑ i, ⟨c i • y i, hmem i⟩ :=
    Subtype.ext (by simp)
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain h | rfl | h := lt_trichotomy (d i) k
  · simp [hc i h, h.ne]
  · rw [ite_eq_left rfl, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← map_smul,
      SetLike.mk_smul_mk]
  · rw [ite_eq_right h.ne', zero_smul, adicSymbol_eq_zero_iff]
    exact Submodule.smul_mem _ _ ((I.stableFiltration ⊤).antitone h (hy i))

/-- Let the `y i ∈ I ^ d i M` have symbols that are linearly independent modulo the symbols of `P`.
If `x ∈ I ^ k M` is a linear combination of the `y i` modulo `P`, with coefficients that are zero or
outside `I`, then only the `y i` with `d i ≥ k` occur. -/
private theorem eq_zero_of_lt_of_sub_sum_smul_mem {P : Submodule A M}
    (hli : LinearIndependent (A ⧸ I) fun i ↦
      (I.adicSymbolSpan P).mkQ (I.adicSymbol (d i) ⟨y i, hy i⟩))
    {c : ι → A} (hcI : ∀ i, c i ∈ I → c i = 0) {k : ℕ} {x : M}
    (hx : x ∈ (I.stableFiltration (⊤ : Submodule A M)).N k) (hxP : x - ∑ i, c i • y i ∈ P)
    (i : ι) (hi : d i < k) : c i = 0 := by
  -- Otherwise let `d i` be minimal; the combination has a nonzero symbol in this degree modulo `P`.
  induction h : d i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst h
    have hc j (hj : d j < d i) : c j = 0 := ih _ hj j (hj.trans hi) rfl
    have hx' := (I.stableFiltration (⊤ : Submodule A M)).antitone hi hx
    have hx₀ := (I.stableFiltration (⊤ : Submodule A M)).mono _ hx'
    let z : (I.stableFiltration (⊤ : Submodule A M)).N (d i) :=
      ⟨x, hx₀⟩ - ⟨_, sum_smul_mem_stableFiltration hy hc⟩
    have h : I.adicSymbol (d i) z ∈ I.adicSymbolSpan P := adicSymbol_mem_adicSymbolSpan hxP
    rw [map_sub, (I.adicSymbol_eq_zero_iff ⟨x, hx₀⟩).2 hx', zero_sub, neg_mem_iff,
      adicSymbol_sum_smul hy hc, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      map_sum] at h
    simp only [map_smul] at h
    have := Fintype.linearIndependent_iff.1 hli _ h i
    rw [ite_eq_left rfl, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hcI i this

/-- If the symbol of `x ∈ I ^ k M` is a combination of symbols of `P` and of the `y i`, then `x` is,
modulo `I ^ (k + 1) M`, a combination of the `y i` modulo `P ∩ I ^ k M`. -/
private theorem exists_sub_sum_smul_mem_of_adicSymbol_mem {P : Submodule A M} {k : ℕ}
    {x : (I.stableFiltration (⊤ : Submodule A M)).N k}
    (hx : I.adicSymbol k x ∈ I.adicSymbolSpan P ⊔
      Submodule.span (A ⧸ I) (Set.range fun i ↦ I.adicSymbol (d i) ⟨y i, hy i⟩)) :
    ∃ (c : ι → A) (z : M), z ∈ P ∧
      x - z - ∑ i, c i • y i ∈ (I.stableFiltration (⊤ : Submodule A M)).N (k + 1) := by
  obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.1 hx
  obtain ⟨γ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw
  obtain ⟨z, hz, hvz⟩ := exists_adicComponent_eq_of_mem_adicSymbolSpan hv k
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective.comp_left (α := ι) γ
  subst hc
  let c' i := if d i = k then c i else 0
  have hc' i (hi : d i < k) : c' i = 0 := ite_eq_right hi.ne
  let w : (I.stableFiltration (⊤ : Submodule A M)).N k :=
    x - z - ⟨_, sum_smul_mem_stableFiltration hy hc'⟩
  refine ⟨c', z, hz, ?_⟩
  -- The symbol of `x - z - ∑ i, c' i • y i` in degree `k` has component zero in degree `k`.
  have hw : I.adicComponent M k (I.adicSymbol k w) = 0 := by
    rw [map_sub, map_sub, map_sub, map_sub, ← hvw, adicSymbol_sum_smul hy hc', map_add, hvz,
      adicComponent_adicSymbol_self, add_sub_cancel_left, sub_eq_zero, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain hi | hi := eq_or_ne (d i) k
    · simp [c', hi]
    · rw [map_smul, map_smul, adicComponent_adicSymbol_of_ne I hi, smul_zero, smul_zero]
  rw [adicComponent_adicSymbol_self] at hw
  exact (Submodule.one_tmul_subquotient_mk_eq_zero_iff (Filtration.smul_le _ k) w).1 hw

end Combination

/-- A family of residue classes lifts to elements that vanish where the classes do. -/
private theorem exists_mk_eq_and_mem_imp_eq_zero {ι : Type*} (γ : ι → A ⧸ I) :
    ∃ c : ι → A, (∀ i, Ideal.Quotient.mk I (c i) = γ i) ∧ ∀ i, c i ∈ I → c i = 0 := by
  classical
  refine ⟨fun i ↦ if γ i = 0 then 0 else (γ i).out, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · simp [h]
    · exact Ideal.Quotient.mk_out _
  · dsimp only at hi ⊢
    split_ifs at hi ⊢ with h
    · rfl
    · exact absurd (by rw [← Ideal.Quotient.mk_out (γ i), Ideal.Quotient.eq_zero_iff_mem.2 hi]) h

end Ideal

/-- If `I • p ≤ q`, a relation between classes in the reduction of `p / q` modulo `I` is a relation
between representatives modulo `q`. -/
private theorem Submodule.one_tmul_subquotient_mk_eq_sum_smul_iff {A : Type*} [CommRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {I : Ideal A} {p q : Submodule A M} (h : I • p ≤ q)
    {ι : Type*} [Fintype ι] (c : ι → A) (y : ι → p) (x : p) :
    (1 : A ⧸ I) ⊗ₜ[A] (Submodule.Quotient.mk x : p.Subquotient q) =
        ∑ i, Ideal.Quotient.mk I (c i) • (1 : A ⧸ I) ⊗ₜ[A] Submodule.Quotient.mk (y i) ↔
      (x : M) - ∑ i, c i • (y i : M) ∈ q := by
  have hsum : ∑ i, Ideal.Quotient.mk I (c i) • (1 : A ⧸ I) ⊗ₜ[A]
      (Submodule.Quotient.mk (y i) : p.Subquotient q) =
        1 ⊗ₜ Submodule.Quotient.mk (∑ i, c i • y i) := by
    simp_rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    simp only [← mkQ_apply, map_sum, map_smul, tmul_sum, tmul_smul]
  rw [hsum, ← sub_eq_zero, ← tmul_sub, ← Submodule.Quotient.mk_sub,
    one_tmul_subquotient_mk_eq_zero_iff h]
  simp

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {F : I.Filtration M} {a h : ℕ}

section Step

variable {κ : Type*} [Fintype κ] {y : κ → F.N a} {d : κ → ℕ}
  (hy : ∀ j, (y j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (d j))

/-- Let `y j ∈ F.N a ∩ I ^ d j M` have symbols that are linearly independent modulo the symbols of
`F.N (a + 1)`. If `x ∈ F.N a ∩ I ^ k M` has the class `∑ j, γ j • [y j]` in `F.N a ⧸ F.N (a + 1)`,
only the `y j` with `d j ≥ k` occur. -/
theorem eq_zero_of_lt_of_one_tmul_mk_eq_sum_smul
    (hli : LinearIndependent (A ⧸ I) fun j ↦
      (I.adicSymbolSpan (F.N (a + 1))).mkQ (I.adicSymbol (d j) ⟨y j, hy j⟩))
    {k : ℕ} {x : F.N a} (hx : (x : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N k)
    {γ : κ → A ⧸ I}
    (hγ : (1 ⊗ₜ Submodule.Quotient.mk x : F.ReducedSubquotient a (a + 1)) =
      ∑ j, γ j • 1 ⊗ₜ Submodule.Quotient.mk (y j))
    {j : κ} (hj : d j < k) : γ j = 0 := by
  obtain ⟨c, hc, hcI⟩ := exists_mk_eq_and_mem_imp_eq_zero γ
  simp only [← hc] at hγ ⊢
  rw [eq_zero_of_lt_of_sub_sum_smul_mem hy hli hcI hx
    ((Submodule.one_tmul_subquotient_mk_eq_sum_smul_iff (F.smul_le a) c y x).1 hγ) j hj, map_zero]

/-- In the situation of `Ideal.Filtration.eq_zero_of_lt_of_one_tmul_mk_eq_sum_smul`, the symbol of
`x` in degree `k` is, modulo the symbols of `F.N (a + 1)`, the sum of the multiples by `γ j` of the
symbols of the `y j` with `d j = k`. -/
theorem adicSymbol_sub_sum_smul_mem_adicSymbolSpan
    (hli : LinearIndependent (A ⧸ I) fun j ↦
      (I.adicSymbolSpan (F.N (a + 1))).mkQ (I.adicSymbol (d j) ⟨y j, hy j⟩))
    {k : ℕ} {x : F.N a} (hx : (x : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N k)
    {γ : κ → A ⧸ I}
    (hγ : (1 ⊗ₜ Submodule.Quotient.mk x : F.ReducedSubquotient a (a + 1)) =
      ∑ j, γ j • 1 ⊗ₜ Submodule.Quotient.mk (y j)) :
    I.adicSymbol k ⟨(x : M), hx⟩ -
        ∑ j, (if d j = k then γ j else 0) • I.adicSymbol (d j) ⟨(y j : M), hy j⟩ ∈
      I.adicSymbolSpan (F.N (a + 1)) := by
  obtain ⟨c, hc, hcI⟩ := exists_mk_eq_and_mem_imp_eq_zero γ
  simp only [← hc] at hγ ⊢
  have hsub := (Submodule.one_tmul_subquotient_mk_eq_sum_smul_iff (F.smul_le a) c y x).1 hγ
  rw [← adicSymbol_sum_smul hy (eq_zero_of_lt_of_sub_sum_smul_mem hy hli hcI hx hsub), ← map_sub]
  exact adicSymbol_mem_adicSymbolSpan hsub

end Step

/-- If the symbols of the `y j ∈ F.N a` span those of `F.N a` modulo those of `F.N (a + 1)`, and
some `I ^ n M` vanishes, the classes of the `y j` span the graded piece `F.N a ⧸ F.N (a + 1)`. -/
private theorem span_one_tmul_mk_eq_top {κ : Type*} [Finite κ] {y : κ → F.N a} {d : κ → ℕ}
    (hy : ∀ j, (y j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (d j))
    (hspan : I.adicSymbolSpan (F.N a) ≤ I.adicSymbolSpan (F.N (a + 1)) ⊔
      Submodule.span (A ⧸ I) (Set.range fun j ↦ I.adicSymbol (d j) ⟨y j, hy j⟩))
    {n : ℕ} (hn : (I.stableFiltration (⊤ : Submodule A M)).N n = ⊥) :
    Submodule.span (A ⧸ I) (Set.range fun j ↦
      (1 ⊗ₜ Submodule.Quotient.mk (y j) : F.ReducedSubquotient a (a + 1))) = ⊤ := by
  have := Fintype.ofFinite κ
  -- By descending induction on `k`, the span contains the classes of the elements of
  -- `F.N a ∩ I ^ k M`.
  suffices H : ∀ k ≤ n, ∀ x : F.N a, (x : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N k →
      (1 ⊗ₜ Submodule.Quotient.mk x : F.ReducedSubquotient a (a + 1)) ∈
        Submodule.span (A ⧸ I) (Set.range fun j ↦
          (1 ⊗ₜ Submodule.Quotient.mk (y j) : F.ReducedSubquotient a (a + 1))) by
    refine Submodule.eq_top_iff'.2 fun v ↦ ?_
    obtain ⟨x, rfl⟩ := TensorProduct.exists_one_tmul_eq (M := (F.N a).Subquotient (F.N (a + 1))) I v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact H 0 n.zero_le x (by simp)
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self =>
    intro x hx
    obtain rfl : x = 0 := Subtype.ext <| (Submodule.mem_bot A).1 (hn ▸ hx)
    simp
  | of_succ k _ ih =>
    intro x hx
    obtain ⟨c, z, hz, hxz⟩ := exists_sub_sum_smul_mem_of_adicSymbol_mem hy (x := ⟨x, hx⟩)
      (hspan (adicSymbol_mem_adicSymbolSpan x.property))
    let w : F.N a := x - ⟨z, F.mono a hz⟩ - ∑ j, c j • y j
    have hw := ih w (by simpa [w] using hxz)
    have hxwz : ((x - w : F.N a) : M) - ∑ j, c j • (y j : M) = z := by
      simp only [w, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
      abel
    have hxw := (Submodule.one_tmul_subquotient_mk_eq_sum_smul_iff (F.smul_le a) c y (x - w)).2
      (by rwa [hxwz])
    rw [← sub_add_cancel x w, Submodule.Quotient.mk_add, tmul_add, hxw]
    exact add_mem (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) hw

/-- If the symbols of the `y j ∈ F.N a` are linearly independent modulo those of `F.N (a + 1)`, the
classes of the `y j` in the graded piece `F.N a ⧸ F.N (a + 1)` are linearly independent. -/
private theorem linearIndependent_one_tmul_mk {κ : Type*} {y : κ → F.N a} {d : κ → ℕ}
    (hy : ∀ j, (y j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (d j))
    (hli : LinearIndependent (A ⧸ I) fun j ↦
      (I.adicSymbolSpan (F.N (a + 1))).mkQ (I.adicSymbol (d j) ⟨y j, hy j⟩)) :
    LinearIndependent (A ⧸ I)
      fun j ↦ (1 ⊗ₜ Submodule.Quotient.mk (y j) : F.ReducedSubquotient a (a + 1)) := by
  rw [linearIndependent_iff_linearIndepOn_finset] at hli ⊢
  -- A relation expresses the class of `0`, and `0` lies in every step `I ^ k M`.
  refine fun s ↦ Fintype.linearIndependent_iff.2 fun γ hγ i ↦
    eq_zero_of_lt_of_one_tmul_mk_eq_sum_smul (fun j : s ↦ hy j) (hli s) (x := 0) (zero_mem _) ?_
      (d i).lt_succ_self
  simpa using hγ.symm

/-! ### Adapted families -/

variable (F h) in
/-- A family adapted to the first `h` steps of `F`: elements `y a j` of `F.N a`, as many as the rank
of the `a`-th graded piece, and degrees `m a j` with `y a j ∈ I ^ m a j M`, such that the symbols
are linearly independent. If the filtration goes from `M` to `0` in these steps and `I` is maximal,
the classes of the `y a j` are a basis of the `a`-th graded piece
(`Ideal.Filtration.AdaptedFamily.basis`). -/
structure AdaptedFamily where
  /-- The rank of the `a`-th graded piece. -/
  rank : Fin h → ℕ
  /-- The elements. -/
  elt (a : Fin h) : Fin (rank a) → F.N a
  /-- The degrees of the symbols. -/
  deg (a : Fin h) : Fin (rank a) → ℕ
  /-- There are as many elements in `F.N a` as the rank of the `a`-th graded piece. -/
  finrank_eq (a : Fin h) : finrank (A ⧸ I) (F.ReducedSubquotient a (a + 1)) = rank a
  /-- The elements lie in the steps of the `I`-adic filtration given by the degrees. -/
  mem_adic (a : Fin h) (j : Fin (rank a)) :
    (elt a j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (deg a j)
  /-- The symbols are linearly independent. -/
  linearIndependent_symbol : LinearIndependent (A ⧸ I) fun q : Σ a, Fin (rank a) ↦
    I.adicSymbol (deg q.1 q.2) ⟨(elt q.1 q.2 : M), mem_adic q.1 q.2⟩

/-- If the filtration goes from `M` to zero in `h` steps, then `I ^ h M = 0`. -/
private theorem stableFiltration_top_N_eq_bot (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    (I.stableFiltration (⊤ : Submodule A M)).N h = ⊥ := by
  rw [stableFiltration_N, eq_bot_iff, ← h₀, ← hh]
  exact F.pow_smul_le h 0

/-- In each step there are elements, as many as the rank of the graded piece, whose symbols are
linearly independent modulo those of the next step. -/
private theorem exists_linearIndependent_mkQ_adicSymbol [I.IsMaximal]
    [F.HasFiniteProjectiveGradedPieces] (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) (a : ℕ) :
    ∃ (r : ℕ) (y : Fin r → F.N a) (d : Fin r → ℕ)
      (hy : ∀ j, (y j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (d j)),
      finrank (A ⧸ I) (F.ReducedSubquotient a (a + 1)) = r ∧
      LinearIndependent (A ⧸ I) fun j ↦
        (I.adicSymbolSpan (F.N (a + 1))).mkQ (I.adicSymbol (d j) ⟨y j, hy j⟩) := by
  let := Ideal.Quotient.field I
  let S := I.adicSymbolSpan (F.N (a + 1))
  let σ (q : Σ m, {x : F.N a // (x : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N m}) :
    I.AdicGraded M := I.adicSymbol q.1 ⟨q.2.val, q.2.property⟩
  -- Choose symbols of `F.N a` that are a basis of their span modulo `S`.
  obtain ⟨κ, q, -, hspan, hli⟩ := exists_linearIndependent' (A ⧸ I) (S.mkQ ∘ σ)
  have hcls := linearIndependent_one_tmul_mk (F := F) (y := fun j ↦ (q j).2.val)
    (d := fun j ↦ (q j).1) (fun j ↦ (q j).2.property) hli
  have : Finite κ := hcls.finite
  have hspan' := span_one_tmul_mk_eq_top (F := F) (y := fun j ↦ (q j).2.val) (d := fun j ↦ (q j).1)
    (fun j ↦ (q j).2.property) ?_ (stableFiltration_top_N_eq_bot h₀ hh)
  · have := Fintype.ofFinite κ
    let e := Fintype.equivFin κ
    exact ⟨Fintype.card κ, fun j ↦ (q (e.symm j)).2.val, fun j ↦ (q (e.symm j)).1,
      fun j ↦ (q (e.symm j)).2.property, finrank_eq_card_basis (Basis.mk hcls hspan'.ge),
      hli.comp _ e.symm.injective⟩
  · rw [← Submodule.comap_map_mkQ, Submodule.map_span, ← Set.range_comp, adicSymbolSpan_le_iff]
    intro m x hx
    exact hspan.ge (Submodule.subset_span ⟨⟨m, ⟨x, hx⟩, x.property⟩, rfl⟩)

/-- **Existence of adapted families.** For `I` maximal, a filtration from `M` to `0` with finite
projective graded pieces has an adapted family. -/
theorem nonempty_adaptedFamily [I.IsMaximal] [F.HasFiniteProjectiveGradedPieces]
    (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) : Nonempty (F.AdaptedFamily h) := by
  choose r y d hy hr hli using exists_linearIndependent_mkQ_adicSymbol h₀ hh
  exact ⟨{
    rank a := r a
    elt a := y a
    deg a := d a
    finrank_eq a := hr a
    mem_adic a := hy a
    linearIndependent_symbol :=
      linearIndependent_sigma_of_mkQ (T := fun a : Fin h ↦ I.adicSymbolSpan (F.N (a + 1)))
        (v := fun (a : Fin h) j ↦ I.adicSymbol (d a j) ⟨y a j, hy a j⟩)
        (fun a b hab j ↦ adicSymbol_mem_adicSymbolSpan (F.antitone hab (y b j).property))
        fun a ↦ hli a }⟩

namespace AdaptedFamily

variable (Y : F.AdaptedFamily h)

section Map

variable {M' : Type*} [AddCommGroup M'] [Module A M'] {G : I.Filtration M'}

/-- The image of an adapted family under an isomorphism that carries the first steps of `F` onto
those of `G`. -/
@[expose, simps]
def map (e : M ≃ₗ[A] M') (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) :
    G.AdaptedFamily h where
  rank := Y.rank
  elt a j := ⟨e (Y.elt a j), hG a a.isLt.le ▸ Submodule.mem_map_of_mem (Y.elt a j).property⟩
  deg := Y.deg
  finrank_eq a := (reducedSubquotientCongr F G e (hG a a.isLt.le)
    (hG (a + 1) a.isLt)).finrank_eq.symm.trans (Y.finrank_eq a)
  mem_adic a j := I.map_mem_stableFiltration_top_N e.toLinearMap (Y.mem_adic a j)
  linearIndependent_symbol := by
    simpa [Function.comp_def] using
      Y.linearIndependent_symbol.map' (I.adicGradedCongr e).toLinearMap (I.adicGradedCongr e).ker

end Map

/-- The symbol of a member of an adapted family. -/
noncomputable abbrev symbol (a : Fin h) (j : Fin (Y.rank a)) : I.AdicGraded M :=
  I.adicSymbol (Y.deg a j) ⟨(Y.elt a j : M), Y.mem_adic a j⟩

/-- The symbols of the members in step `a` are symbols of `F.N a`. -/
theorem symbol_mem_adicSymbolSpan (a : Fin h) (j : Fin (Y.rank a)) :
    Y.symbol a j ∈ I.adicSymbolSpan (F.N a) :=
  adicSymbol_mem_adicSymbolSpan (Y.elt a j).property

/-- If the symbols of `F.N (a + 1)` are spanned by those of the members of the family in later
steps, the symbols of the members in step `a` are linearly independent modulo them. -/
private theorem linearIndependent_mkQ_symbol_of_le {a : Fin h}
    (ha : I.adicSymbolSpan (F.N (a + 1)) ≤ Submodule.span (A ⧸ I)
      ((fun q : Σ a, Fin (Y.rank a) ↦ Y.symbol q.1 q.2) '' {q | (a : ℕ) + 1 ≤ q.1})) :
    LinearIndependent (A ⧸ I) fun j ↦
      (I.adicSymbolSpan (F.N (a + 1))).mkQ (Y.symbol a j) := by
  have hY : LinearIndepOn (A ⧸ I) (fun q : Σ a, Fin (Y.rank a) ↦ Y.symbol q.1 q.2) Set.univ :=
    Y.linearIndependent_symbol.linearIndepOn _
  have := hY.comp_sdiff_of_ker_le_span (Set.subset_univ {q | (a : ℕ) + 1 ≤ q.1})
    (φ := (I.adicSymbolSpan (F.N (a + 1))).mkQ) (by rwa [Submodule.ker_mkQ])
  exact this.comp (fun j ↦ ⟨⟨a, j⟩, by simp⟩) fun j j' h ↦ by simpa using h

variable [I.IsMaximal] [F.HasFiniteProjectiveGradedPieces]

/-- The classes of the members in step `a` span the `a`-th graded piece, if the symbols are linearly
independent modulo those of the next step. -/
private theorem span_mk_eq_top_of_linearIndependent {a : Fin h}
    (hli : LinearIndependent (A ⧸ I) fun j ↦
      (I.adicSymbolSpan (F.N (a + 1))).mkQ (Y.symbol a j)) :
    Submodule.span (A ⧸ I) (Set.range fun j ↦
      (1 ⊗ₜ Submodule.Quotient.mk (Y.elt a j) : F.ReducedSubquotient a (a + 1))) = ⊤ :=
  let := Ideal.Quotient.field I
  (linearIndependent_one_tmul_mk (Y.mem_adic a) hli).span_eq_top_of_card_eq_finrank'
    (by simp [Y.finrank_eq a])

/-- The symbols of `F.N a` are spanned by those of the members of an adapted family in the steps
from `a` on. -/
theorem adicSymbolSpan_le (hh : F.N h = ⊥) {a : ℕ} (ha : a ≤ h) :
    I.adicSymbolSpan (F.N a) ≤ Submodule.span (A ⧸ I)
      ((fun q : Σ a, Fin (Y.rank a) ↦ Y.symbol q.1 q.2) '' {q | a ≤ q.1}) := by
  induction ha using Nat.decreasingInduction with
  | self => simp [hh]
  | of_succ a ha ih =>
    have hli := Y.linearIndependent_mkQ_symbol_of_le (a := ⟨a, ha⟩) ih
    refine adicSymbolSpan_le_iff.2 fun m x hx ↦ ?_
    obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      ((Y.span_mk_eq_top_of_linearIndependent hli).ge
        (Submodule.mem_top (x := 1 ⊗ₜ Submodule.Quotient.mk ⟨x, hx⟩)))
    have hsub := adicSymbol_sub_sum_smul_mem_adicSymbolSpan (Y.mem_adic ⟨a, ha⟩) hli x.property
      hγ.symm
    refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ fun j _ ↦ ?_)).1
      (Submodule.span_mono (Set.image_mono fun q hq ↦ ?_) (ih hsub))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨a, ha⟩, j⟩, by simp, rfl⟩)
    · exact (Nat.le_succ a).trans hq

/-- The symbols of the members of an adapted family in step `a` are linearly independent modulo the
symbols of the next step. -/
theorem linearIndependent_mkQ_symbol (hh : F.N h = ⊥) (a : Fin h) :
    LinearIndependent (A ⧸ I) fun j ↦
      (I.adicSymbolSpan (F.N (a + 1))).mkQ (Y.symbol a j) :=
  Y.linearIndependent_mkQ_symbol_of_le (Y.adicSymbolSpan_le hh a.isLt)

/-- The members of an adapted family in step `a` give a basis of the `a`-th graded piece. -/
noncomputable def basis (hh : F.N h = ⊥) (a : Fin h) :
    Basis (Fin (Y.rank a)) (A ⧸ I) (F.ReducedSubquotient a (a + 1)) :=
  .mk (linearIndependent_one_tmul_mk (Y.mem_adic a) (Y.linearIndependent_mkQ_symbol hh a))
    (Y.span_mk_eq_top_of_linearIndependent (Y.linearIndependent_mkQ_symbol hh a)).ge

/-- The vectors of the basis are the classes of the members of the family. -/
@[simp]
theorem basis_apply (hh : F.N h = ⊥) (a : Fin h) (j : Fin (Y.rank a)) :
    Y.basis hh a j = 1 ⊗ₜ Submodule.Quotient.mk (Y.elt a j) := by
  simp [basis]

/-- The symbols of the members of an adapted family are a basis of the `I`-adic graded module. -/
noncomputable def symbolBasis (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    Basis (Σ a, Fin (Y.rank a)) (A ⧸ I) (I.AdicGraded M) :=
  .mk Y.linearIndependent_symbol (by
    simpa [h₀, Set.image_univ] using Y.adicSymbolSpan_le hh h.zero_le)

/-- The vectors of the basis are the symbols of the members of the family. -/
@[simp]
theorem symbolBasis_apply (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) (q : Σ a, Fin (Y.rank a)) :
    Y.symbolBasis h₀ hh q = Y.symbol q.1 q.2 := by
  simp [symbolBasis]

end AdaptedFamily

end Ideal.Filtration
