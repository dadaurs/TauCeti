/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import D1aD.Adapted
public import TauCeti.RingTheory.Filtration.Demazure.DeterminantLine
import D1aD.WedgeKer
import D1aD.WeightTriangular
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# The determinant line of a filtration and the `I`-adic graded module

Let `I` be a maximal ideal of a commutative ring `A`, and let `F` be an `I`-filtration of an
`A`-module `M` with `F.N 0 = M` and `F.N h = 0`, whose graded pieces are finite over the field
`A ⧸ I`. This file identifies the determinant line of `F` with the determinant of the `I`-adic
graded module of `M`,

`⨂ a < h, det (F.N a ⧸ F.N (a + 1)) ≃ det (⨁ m, I ^ m M ⧸ I ^ (m + 1) M)`

(`Ideal.Filtration.detLineAdicEquiv`). The right-hand side does not depend on `F`, so this compares
the determinant lines of any two filtrations of `M`, also when `I` does not kill `M`.

The isomorphism is given by its value on families `y a j ∈ F.N a` adapted to `F`
(`Ideal.Filtration.AdaptedFamily`): it sends the tensor product of the exterior products
`⋀ j, [y a j]` of the classes to the exterior product of all the symbols of the `y a j`
(`Ideal.Filtration.coe_detLineAdicEquiv_tprod`). This is independent of the family. Indeed, the
matrix between the classes of two adapted families in one step is block triangular for the degrees
of the symbols, and its diagonal blocks give the matrix between the symbols, modulo those of the
next step. So both have the same determinant.

The isomorphism is natural for isomorphisms of `M` and invariant under refinement of `F`.

## Implementation notes

In the exterior product of the symbols the steps come in decreasing order, beginning with the last
step `a = h - 1`. This is the convention of `Ideal.Filtration.detSubquotientEquiv`, where the
determinant of a submodule comes before that of the quotient. With this order no signs occur in the
compatibility with `Ideal.Filtration.detLineRefineOfEqZero`. To join the members of an adapted
family in several steps, the proofs list the members in this order.

## Main definitions

* `Ideal.Filtration.AdaptedFamily.wedge`: the exterior product of the classes of the members of an
  adapted family in one step.
* `Ideal.Filtration.AdaptedFamily.symbolProd`: the exterior product of all the symbols.
* `Ideal.Filtration.detLineAdicEquiv`: the determinant line of a filtration is the determinant of
  the `I`-adic graded module.
* `Ideal.DemazureFiltration.detLineAdicEquiv`: the special case of a Demazure filtration.

## Main results

* `Ideal.Filtration.coe_detLineAdicEquiv_tprod`: the value on an adapted family.
* `Ideal.Filtration.detLineAdicEquiv_detLineCongr`: naturality for isomorphisms of modules.
* `Ideal.Filtration.detLineAdicEquiv_detLineRefineOfEqZero`: invariance under refinement.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 8.8.
* F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves I:
  Preliminaries on "det" and "Div"*, Math. Scand. 39 (1976), Chapter I.
-/

public section

open Module TauCeti TensorProduct

/-! ### Lists of indices -/

section IndexList

variable {h : ℕ} (r : Fin h → ℕ)

/-- The indices `(c, j)` with `a ≤ c < b` and `j < r c`, for `r : Fin h → ℕ`, ordered by decreasing
`c` and then increasing `j`. -/
private def indexList (a : ℕ) : ℕ → List (Σ c, Fin (r c))
  | 0 => []
  | b + 1 =>
    if hb : a ≤ b ∧ b < h then
      List.ofFn (Sigma.mk (β := fun c ↦ Fin (r c)) ⟨b, hb.2⟩) ++ indexList a b
    else indexList a b

/-- The indices of the last step come first. -/
private theorem indexList_succ {a b : ℕ} (hab : a ≤ b) (hb : b < h) :
    indexList r a (b + 1) =
      List.ofFn (Sigma.mk (β := fun c ↦ Fin (r c)) ⟨b, hb⟩) ++ indexList r a b := by
  simp [indexList, hab, hb]

private theorem mem_indexList_iff {a b : ℕ} {q : Σ c, Fin (r c)} :
    q ∈ indexList r a b ↔ a ≤ q.1 ∧ (q.1 : ℕ) < b := by
  induction b with
  | zero => simp [indexList]
  | succ b ih =>
    obtain ⟨c, j⟩ := q
    rw [indexList]
    split_ifs with hb
    · rw [List.mem_append, ih, List.mem_ofFn', Set.mem_range]
      constructor
      · rintro (⟨j, hj⟩ | h)
        · obtain rfl := congrArg Sigma.fst hj
          exact ⟨hb.1, b.lt_succ_self⟩
        · exact ⟨h.1, h.2.trans b.lt_succ_self⟩
      · rintro ⟨hac, hcb⟩
        obtain hcb | hcb := (Nat.lt_succ_iff.1 hcb).lt_or_eq
        · exact .inr ⟨hac, hcb⟩
        · obtain rfl : c = ⟨b, hb.2⟩ := Fin.ext hcb
          exact .inl ⟨j, rfl⟩
    · rw [ih]
      have := c.isLt
      simp only
      omega

private theorem nodup_indexList (a b : ℕ) : (indexList r a b).Nodup := by
  induction b with
  | zero => simp [indexList]
  | succ b ih =>
    rw [indexList]
    split_ifs with hb
    · refine List.Nodup.append (List.nodup_ofFn.2 sigma_mk_injective) ih fun q hq hq' ↦ ?_
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hq
      exact lt_irrefl _ ((mem_indexList_iff r).1 hq').2
    · exact ih

private theorem indexList_self (a : ℕ) : indexList r a a = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ hq ↦
    let ⟨h₁, h₂⟩ := (mem_indexList_iff r).1 hq
    (h₁.trans_lt h₂).false

private theorem indexList_append {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ h) :
    indexList r a c = indexList r b c ++ indexList r a b := by
  induction c, hbc using Nat.le_induction with
  | base => rw [indexList_self, List.nil_append]
  | succ c hbc ih =>
    rw [indexList_succ r (hab.trans hbc) hc, indexList_succ r hbc hc, ih (c.le_succ.trans hc),
      List.append_assoc]

/-- If `P 0 = 1` and `P (i + 1) = B i * P i`, then `P n` is the product `B (n - 1) * ⋯ * B 0`. -/
private theorem prod_ofFn_rev_eq {E : Type*} [Monoid E] {n : ℕ} {B : Fin n → E} {P : ℕ → E}
    (h₀ : P 0 = 1) (hP : ∀ i : Fin n, P (i + 1) = B i * P i) :
    (List.ofFn fun i : Fin n ↦ B i.rev).prod = P n := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have := ih (B := fun i ↦ B i.castSucc) fun i ↦ hP i.castSucc
    simp only [List.ofFn_succ, Fin.rev_zero, Fin.rev_succ, List.prod_cons, this]
    exact (hP (Fin.last n)).symm

/-- The exterior product of the vectors `v q`, for `q` in a list. -/
private theorem prod_map_ι_eq_ιMulti {R V κ : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (l : List κ) (v : κ → V) :
    (l.map fun q ↦ ExteriorAlgebra.ι R (v q)).prod =
      ExteriorAlgebra.ιMulti R l.length fun k ↦ v (l.get k) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  congr 1
  conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, Function.comp_def]

/-- A sequence that increases up to `n` is monotone up to `n`. -/
private theorem monotoneOn_Iic_of_forall_le_succ {s : ℕ → ℕ} {n : ℕ}
    (hs : ∀ i < n, s i ≤ s (i + 1)) : MonotoneOn s (Set.Iic n) :=
  monotoneOn_of_le_add_one Set.ordConnected_Iic fun i _ _ hi ↦ hs i (Nat.lt_of_succ_le hi)

/-- The indices in the segments from `s i` to `s (i + 1)` are distinct. -/
private theorem injective_get_indexList {s : ℕ → ℕ} {n : ℕ} (hs : ∀ i < n, s i ≤ s (i + 1)) :
    Function.Injective fun q : Σ i : Fin n, Fin (indexList r (s i) (s (i + 1))).length ↦
      (indexList r (s q.1) (s (q.1 + 1))).get q.2 := by
  have hlt {i j : Fin n} {k l} (hij : i < j)
      (h : (indexList r (s i) (s (i + 1))).get k = (indexList r (s j) (s (j + 1))).get l) :
      False := by
    have h₁ := ((mem_indexList_iff r).1 (List.get_mem _ k)).2
    have h₂ := ((mem_indexList_iff r).1 (List.get_mem _ l)).1
    rw [← h] at h₂
    exact (h₁.trans_le ((monotoneOn_Iic_of_forall_le_succ hs i.isLt j.isLt.le
      (Fin.lt_def.1 hij)).trans h₂)).false
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  obtain hij | rfl | hij := lt_trichotomy i j
  · exact (hlt hij h).elim
  · exact congrArg _ (List.nodup_iff_injective_get.1 (nodup_indexList r _ _) h)
  · exact (hlt hij h.symm).elim

/-- A finite sequence of elements extends to an infinite one. -/
private theorem exists_forall_fin_eq {β : ℕ → Type*} [∀ i, Zero (β i)] {n : ℕ}
    (w : ∀ i : Fin n, β i) : ∃ z : ∀ i, β i, ∀ i : Fin n, z i = w i :=
  ⟨fun i ↦ if hi : i < n then w ⟨i, hi⟩ else 0, fun i ↦ by simp⟩

end IndexList

/-- Multiply `ω` by the factors `W (n - 1), …, W 0` in this order. If replacing `W a` by `W' a`
multiplies such products by `t a`, as soon as the vectors of `S (a + 1)` are killed by the factors
before, the whole product is multiplied by `∏ a, t a`. -/
private theorem mul_prod_ofFn_rev_eq_smul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {S : ℕ → Submodule R V} {n : ℕ} {W W' : Fin n → ExteriorAlgebra R V} {t : Fin n → R}
    (hW : ∀ (a : Fin n) ω, S (a + 1) ≤ ExteriorAlgebra.wedgeKer ω → ω * W' a = t a • (ω * W a))
    (hS : ∀ (a : Fin n) ω, S (a + 1) ≤ ExteriorAlgebra.wedgeKer ω →
      S a ≤ ExteriorAlgebra.wedgeKer (ω * W a))
    {ω : ExteriorAlgebra R V} (hω : S n ≤ ExteriorAlgebra.wedgeKer ω) :
    ω * (List.ofFn fun a : Fin n ↦ W' a.rev).prod =
      (∏ a, t a) • (ω * (List.ofFn fun a : Fin n ↦ W a.rev).prod) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    have := ih (W := fun a ↦ W a.castSucc) (W' := fun a ↦ W' a.castSucc) (t := fun a ↦ t a.castSucc)
      (fun a ↦ hW a.castSucc) (fun a ↦ hS a.castSucc) (hS (Fin.last n) ω hω)
    simp only [List.ofFn_succ, Fin.rev_zero, Fin.rev_succ, List.prod_cons, ← mul_assoc,
      Fin.prod_univ_castSucc]
    rw [hW (Fin.last n) ω hω, smul_mul_assoc, this, smul_smul, mul_comm]

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {F G : I.Filtration M} {a h : ℕ} {s : ℕ → ℕ}

/-! ### Exterior products over the steps of an adapted family -/

namespace AdaptedFamily

variable (Y : F.AdaptedFamily h)

/-- The exterior product of the symbols of the members of an adapted family, starting with the last
step. -/
noncomputable def symbolProd : ExteriorAlgebra (A ⧸ I) (I.AdicGraded M) :=
  (List.ofFn fun a : Fin h ↦
    ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a.rev) (Y.symbol a.rev)).prod

/-- The definition of `Ideal.Filtration.AdaptedFamily.symbolProd`. -/
theorem symbolProd_def : Y.symbolProd = (List.ofFn fun a : Fin h ↦
    ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a.rev) (Y.symbol a.rev)).prod :=
  (rfl)

/-- The product of the symbols of the image of an adapted family. -/
theorem symbolProd_map {M' : Type*} [AddCommGroup M'] [Module A M'] {G : I.Filtration M'}
    (e : M ≃ₗ[A] M') (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) :
    (Y.map e hG).symbolProd =
      ExteriorAlgebra.map (I.adicGradedCongr e).toLinearMap Y.symbolProd := by
  have hsymbol a : (Y.map e hG).symbol a = I.adicGradedCongr e ∘ Y.symbol a :=
    funext fun j ↦ (I.adicGradedCongr_adicSymbol e (Y.deg a j) ⟨Y.elt a j, Y.mem_adic a j⟩).symm
  simp only [symbolProd, map_list_prod, List.map_ofFn, Function.comp_def,
    ExteriorAlgebra.map_apply_ιMulti, hsymbol]
  -- The ranks of the image of the family are those of the family.
  rfl

/-- The product of the symbols over the list of indices. -/
private theorem symbolProd_eq : Y.symbolProd =
    ((indexList Y.rank 0 h).map fun q ↦ ExteriorAlgebra.ι (A ⧸ I) (Y.symbol q.1 q.2)).prod := by
  refine prod_ofFn_rev_eq (P := fun b ↦
    ((indexList Y.rank 0 b).map fun q ↦ ExteriorAlgebra.ι (A ⧸ I) (Y.symbol q.1 q.2)).prod)
    (B := fun a ↦ ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) (Y.symbol a)) (by simp [indexList])
    fun a ↦ ?_
  rw [indexList_succ _ (Nat.zero_le _) a.isLt, List.map_append, List.prod_append, List.map_ofFn,
    ExteriorAlgebra.ιMulti_apply, Function.comp_def]

/-- The list of all indices has the length of the family. -/
private theorem length_indexList :
    (indexList Y.rank 0 h).length = Fintype.card (Σ a, Fin (Y.rank a)) := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_indexList _ _ _), ← Finset.card_univ]
  exact congrArg _ (Finset.eq_univ_iff_forall.2 fun q ↦
    List.mem_toFinset.2 ((mem_indexList_iff _).2 ⟨Nat.zero_le _, q.1.isLt⟩))

/-- The class of a member of an adapted family in the subquotient `F.N a / F.N b`; it is `0` for the
members that do not lie in `F.N a`. -/
private noncomputable def cls (a b : ℕ) (q : Σ c, Fin (Y.rank c)) : F.ReducedSubquotient a b :=
  if hq : a ≤ q.1 then
    1 ⊗ₜ Submodule.Quotient.mk ⟨Y.elt q.1 q.2, F.antitone hq (Y.elt q.1 q.2).property⟩
  else 0

/-- The exterior product of the classes in `F.N a / F.N b` of the members of an adapted family in
the steps from `a` to `b`, starting with the last step. -/
private noncomputable def segProd (a b : ℕ) :
    ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a b) :=
  ((indexList Y.rank a b).map fun q ↦ ExteriorAlgebra.ι (A ⧸ I) (Y.cls a b q)).prod

private theorem segProd_self (a : ℕ) : Y.segProd a a = 1 := by
  simp [segProd, indexList_self]

end AdaptedFamily

section HasFiniteProjectiveGradedPieces

variable [F.HasFiniteProjectiveGradedPieces]

/-- Appending the next factor to a tensor product of members of a sequence. -/
private theorem detLineSuccEquiv_tprod (n : ℕ)
    (x : ∀ c : ℕ, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient c (c + 1))) :
    F.detLineSuccEquiv n (PiTensorProduct.tprod (A ⧸ I) (fun c : Fin n ↦ x c) ⊗ₜ x n) =
      PiTensorProduct.tprod (A ⧸ I) fun c : Fin (n + 1) ↦ x c := by
  rw [detLineSuccEquiv_tprod_tmul]
  refine congrArg _ (funext fun c ↦ ?_)
  refine Fin.lastCases ?_ (fun c ↦ ?_) c
  · simp
  · simp

namespace AdaptedFamily

variable (Y : F.AdaptedFamily h)

/-- The product over the steps from `a` to `b + 1` is that of the step `b` and of the steps from `a`
to `b`, in the determinant of the subquotient. -/
private theorem coe_detSubquotientEquiv_eq_segProd {a b : ℕ} (hab : a ≤ b) (hb : b < h)
    (hI : I • F.N a ≤ F.N (b + 1)) {u : F.detSubquotient (F.smul_le b)}
    (hu : (u : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient b (b + 1))) = Y.segProd b (b + 1))
    {v : F.detSubquotient (hI.trans (F.mono b))}
    (hv : (v : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a b)) = Y.segProd a b) :
    (detSubquotientEquiv hab b.le_succ hI (u ⊗ₜ v) :
      ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a (b + 1))) = Y.segProd a (b + 1) := by
  rw [coe_detSubquotientEquiv_tmul hab b.le_succ hI u v (y := ((indexList Y.rank a b).map fun q ↦
    ExteriorAlgebra.ι (A ⧸ I) (Y.cls a (b + 1) q)).prod), hu, segProd, segProd, map_list_prod,
    indexList_append _ hab b.le_succ hb, List.map_append, List.prod_append, List.map_map]
  · congr 2
    refine List.map_congr_left fun q hq ↦ ?_
    have hbq := ((mem_indexList_iff _).1 hq).1
    simp [cls, hbq, hab.trans hbq]
  · rw [hv, segProd, map_list_prod, List.map_map]
    refine congrArg _ (List.map_congr_left fun q hq ↦ ?_)
    simp [cls, ((mem_indexList_iff _).1 hq).1]

/-- The product over the steps of a subquotient killed by `I` lies in its determinant. -/
private theorem exists_coe_eq_segProd {a b : ℕ} (hab : a ≤ b) (hb : b ≤ h)
    {x : ∀ c : ℕ, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient c (c + 1))}
    (hx : ∀ c < h, (x c : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient c (c + 1))) =
      Y.segProd c (c + 1))
    (hI : I • F.N a ≤ F.N b) : ∃ u : F.detSubquotient hI,
      (u : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a b)) = Y.segProd a b := by
  induction b, hab using Nat.le_induction with
  | base =>
    exact ⟨(projectiveDeterminantEquivOfSubsingleton (A ⧸ I) (F.ReducedSubquotient a a)).symm 1,
      by simp [segProd_self]⟩
  | succ b hab ih =>
    obtain ⟨v, hv⟩ := ih (b.le_succ.trans hb) (hI.trans (F.mono b))
    exact ⟨_, Y.coe_detSubquotientEquiv_eq_segProd hab hb hI (hx b hb) hv⟩

/-- Extending the tensor product of the exterior products in the steps before `a` by the product
over the steps from `a` to `b` gives the tensor product over the steps before `b`. -/
private theorem detLineExtend_tprod_tmul {a b : ℕ} (hab : a ≤ b) (hb : b ≤ h)
    {x : ∀ c : ℕ, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient c (c + 1))}
    (hx : ∀ c < h, (x c : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient c (c + 1))) =
      Y.segProd c (c + 1))
    (hI : I • F.N a ≤ F.N b) {u : F.detSubquotient hI}
    (hu : (u : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a b)) = Y.segProd a b) :
    detLineExtend hab hI (PiTensorProduct.tprod (A ⧸ I) (fun c : Fin a ↦ x c) ⊗ₜ u) =
      PiTensorProduct.tprod (A ⧸ I) fun c : Fin b ↦ x c := by
  induction b, hab using Nat.le_induction with
  | base =>
    obtain rfl : u = (projectiveDeterminantEquivOfSubsingleton (A ⧸ I)
        (F.ReducedSubquotient a a)).symm 1 := Subtype.ext (by simp [hu, segProd_self])
    simp
  | succ b hab ih =>
    have hI' := hI.trans (F.mono b)
    obtain ⟨v, hv⟩ := Y.exists_coe_eq_segProd hab (b.le_succ.trans hb) hx hI'
    obtain rfl : detSubquotientEquiv hab b.le_succ hI (x b ⊗ₜ v) = u :=
      Subtype.ext ((Y.coe_detSubquotientEquiv_eq_segProd hab hb hI (hx b hb) hv).trans hu.symm)
    rw [detLineExtend_succ_tmul, ih (b.le_succ.trans hb) hI' hv, detLineSuccEquiv_tprod]

variable [G.HasFiniteProjectiveGradedPieces]

/-- If the `z i` in the determinants of the graded pieces of `F` are the products over the steps of
`G` from `s i` to `s (i + 1)`, refinement sends their tensor product to that for the steps
of `G`. -/
private theorem detLineRefine_tprod_tmul_tprod (Y : G.AdaptedFamily h)
    {x : ∀ c : ℕ, projectiveDeterminant (A ⧸ I) (G.ReducedSubquotient c (c + 1))}
    (hx : ∀ c < h, (x c : ExteriorAlgebra (A ⧸ I) (G.ReducedSubquotient c (c + 1))) =
      Y.segProd c (c + 1))
    {z : ∀ i : ℕ, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1))} {k : ℕ}
    (hs : ∀ i < k, s i ≤ s (i + 1)) (hF : ∀ i ≤ k, F.N i = G.N (s i)) (hk : s k ≤ h)
    (hz : ∀ i (hi : i < k), ExteriorAlgebra.map (reducedSubquotientCongr F G (.refl A M)
      (by simpa using hF i hi.le) (by simpa using hF (i + 1) hi)).toLinearMap (z i) =
        Y.segProd (s i) (s (i + 1))) :
    detLineRefine hs hF (PiTensorProduct.tprod (A ⧸ I) (fun c : Fin (s 0) ↦ x c) ⊗ₜ
        PiTensorProduct.tprod (A ⧸ I) fun i : Fin k ↦ z i) =
      PiTensorProduct.tprod (A ⧸ I) fun c : Fin (s k) ↦ x c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := projective_reducedSubquotient
      (smul_N_le_of_refinement (hF k k.le_succ) (hF (k + 1) le_rfl))
    rw [← detLineSuccEquiv_tprod, detLineRefine_succ_tmul,
      ih (fun i hi ↦ hs i (hi.trans k.lt_succ_self)) (fun i hi ↦ hF i (hi.trans k.le_succ))
        ((hs k k.lt_succ_self).trans hk) fun i hi ↦ hz i (hi.trans k.lt_succ_self)]
    exact Y.detLineExtend_tprod_tmul _ hk hx _
      ((LinearEquiv.coe_projectiveDeterminantCongr_apply _ _).trans (hz k k.lt_succ_self))

end AdaptedFamily

end HasFiniteProjectiveGradedPieces

/-! ### Comparison of two adapted families in one step -/

section Step

variable {r : ℕ} {y y' : Fin r → F.N a} {d d' : Fin r → ℕ}
  (hy : ∀ j, (y j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (d j))
  (hy' : ∀ j, (y' j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (d' j))

/-- The matrix between two families of elements of `F.N a`, where the symbols of the first are
linearly independent modulo those of `F.N (a + 1)`: it is triangular for the degrees, and its
entries between equal degrees express the symbols of the second family by those of the first. -/
private theorem exists_matrix_eq_sum_smul
    (hli : LinearIndependent (A ⧸ I) fun j ↦
      (I.adicSymbolSpan (F.N (a + 1))).mkQ (I.adicSymbol (d j) ⟨(y j : M), hy j⟩))
    (hspan : Submodule.span (A ⧸ I) (Set.range fun j ↦
      ((1 : A ⧸ I) ⊗ₜ Submodule.Quotient.mk (y j) : F.ReducedSubquotient a (a + 1))) = ⊤) :
    ∃ C : Matrix (Fin r) (Fin r) (A ⧸ I),
      (∀ j, ((1 : A ⧸ I) ⊗ₜ Submodule.Quotient.mk (y' j) : F.ReducedSubquotient a (a + 1)) =
        ∑ i, C j i • 1 ⊗ₜ Submodule.Quotient.mk (y i)) ∧
      (∀ j i, d i < d' j → C j i = 0) ∧
      ∀ j, I.adicSymbol (d' j) ⟨(y' j : M), hy' j⟩ -
        ∑ i, (if d' j = d i then C j i else 0) • I.adicSymbol (d i) ⟨(y i : M), hy i⟩ ∈
          I.adicSymbolSpan (F.N (a + 1)) := by
  have hC j := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan.ge (Submodule.mem_top
    (x := (1 : A ⧸ I) ⊗ₜ Submodule.Quotient.mk (y' j))))
  choose C hC using hC
  exact ⟨C, fun j ↦ (hC j).symm,
    fun j i ↦ eq_zero_of_lt_of_one_tmul_mk_eq_sum_smul hy hli (hy' j) (hC j).symm,
    fun j ↦ by simpa only [eq_comm] using
      adicSymbol_sub_sum_smul_mem_adicSymbolSpan hy hli (hy' j) (hC j).symm⟩

/-- The exterior products of the classes of two families change by the determinant of the matrix
between them. If the second family is a basis, too, the determinant is not zero. -/
private theorem ιMulti_eq_det_smul_and_det_ne_zero [I.IsMaximal]
    {C : Matrix (Fin r) (Fin r) (A ⧸ I)} {P : Type*} [AddCommGroup P] [Module (A ⧸ I) P]
    {b b' : Fin r → P}
    (hb' : LinearIndependent (A ⧸ I) b') (hC : ∀ j, b' j = ∑ i, C j i • b i) :
    ExteriorAlgebra.ιMulti (A ⧸ I) r b' = C.det • ExteriorAlgebra.ιMulti (A ⧸ I) r b ∧
      C.det ≠ 0 := by
  let := Ideal.Quotient.field I
  have h : ExteriorAlgebra.ιMulti (A ⧸ I) r b' = C.det • ExteriorAlgebra.ιMulti (A ⧸ I) r b := by
    rw [← AlternatingMap.map_sum_smul]
    exact congrArg _ (funext hC)
  refine ⟨h, fun h₀ ↦ (exteriorPower.ιMulti_ne_zero_iff b').2 hb' (Subtype.ext ?_)⟩
  rw [exteriorPower.ιMulti_apply_coe, h, h₀, zero_smul, Submodule.coe_zero]

/-- Two families as in `exists_matrix_eq_sum_smul` have the same sum of degrees, and their exterior
products change by the same scalar in the graded piece of `F` and, modulo the symbols of
`F.N (a + 1)`, in the `I`-adic graded module. -/
private theorem exists_ιMulti_eq_smul_of_eq [I.IsMaximal]
    {r' : ℕ} (hr : r = r') {y' : Fin r' → F.N a} {d' : Fin r' → ℕ}
    (hy' : ∀ j, (y' j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (d' j))
    (b : Basis (Fin r) (A ⧸ I) (F.ReducedSubquotient a (a + 1)))
    (hb : ∀ j, b j = 1 ⊗ₜ Submodule.Quotient.mk (y j))
    (b' : Basis (Fin r') (A ⧸ I) (F.ReducedSubquotient a (a + 1)))
    (hb' : ∀ j, b' j = 1 ⊗ₜ Submodule.Quotient.mk (y' j))
    (hli : LinearIndependent (A ⧸ I) fun j ↦
      (I.adicSymbolSpan (F.N (a + 1))).mkQ (I.adicSymbol (d j) ⟨(y j : M), hy j⟩))
    (hli' : LinearIndependent (A ⧸ I) fun j ↦
      (I.adicSymbolSpan (F.N (a + 1))).mkQ (I.adicSymbol (d' j) ⟨(y' j : M), hy' j⟩)) :
    ∃ t : A ⧸ I, ExteriorAlgebra.ιMulti (A ⧸ I) r' b' = t • ExteriorAlgebra.ιMulti (A ⧸ I) r b ∧
      ∀ ω, I.adicSymbolSpan (F.N (a + 1)) ≤ ExteriorAlgebra.wedgeKer ω →
        ω * ExteriorAlgebra.ιMulti (A ⧸ I) r' (fun j ↦ I.adicSymbol (d' j) ⟨(y' j : M), hy' j⟩) =
          t • (ω * ExteriorAlgebra.ιMulti (A ⧸ I) r fun j ↦
            I.adicSymbol (d j) ⟨(y j : M), hy j⟩) := by
  subst hr
  obtain ⟨C, hC, hC₀, hCσ⟩ := exists_matrix_eq_sum_smul hy hy' hli (by simp [← hb, b.span_eq])
  obtain ⟨C', hC', hC'₀, -⟩ := exists_matrix_eq_sum_smul hy' hy hli' (by simp [← hb', b'.span_eq])
  simp only [← hb, ← hb'] at hC hC'
  obtain ⟨h, hdet⟩ := ιMulti_eq_det_smul_and_det_ne_zero b'.linearIndependent hC
  have hdet' := (ιMulti_eq_det_smul_and_det_ne_zero b.linearIndependent hC').2
  -- Both determinants are nonzero, so the sums of the degrees agree, and only the entries of `C`
  -- between equal degrees contribute to its determinant.
  have hsum := (Matrix.sum_le_sum_of_det_ne_zero hC₀ hdet).antisymm
    (Matrix.sum_le_sum_of_det_ne_zero hC'₀ hdet')
  refine ⟨C.det, h, fun ω hω ↦ ?_⟩
  rw [ExteriorAlgebra.mul_ιMulti_eq_of_sub_mem_wedgeKer ω fun j ↦ hω (hCσ j),
    Matrix.det_eq_det_ite_of_sum_eq hC₀ hsum, ← mul_smul_comm, ← AlternatingMap.map_sum_smul]
  simp only [Matrix.of_apply]

end Step

/-! ### The comparison -/

variable [I.IsMaximal] [F.HasFiniteProjectiveGradedPieces]

namespace AdaptedFamily

variable (Y Y' : F.AdaptedFamily h)

/-- **Comparison of two adapted families in one step.** The exterior products of the classes and of
the symbols of the members in one step change by the same scalar, the symbols being read modulo
those of the next step. -/
private theorem exists_ιMulti_eq_smul (hh : F.N h = ⊥) (a : Fin h) :
    ∃ t : A ⧸ I,
      ExteriorAlgebra.ιMulti (A ⧸ I) (Y'.rank a) (Y'.basis hh a) =
        t • ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) (Y.basis hh a) ∧
      ∀ ω, I.adicSymbolSpan (F.N (a + 1)) ≤ ExteriorAlgebra.wedgeKer ω →
        ω * ExteriorAlgebra.ιMulti (A ⧸ I) (Y'.rank a) (Y'.symbol a) =
          t • (ω * ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) (Y.symbol a)) :=
  exists_ιMulti_eq_smul_of_eq (Y.mem_adic a) ((Y.finrank_eq a).symm.trans (Y'.finrank_eq a))
    (Y'.mem_adic a) (Y.basis hh a) (Y.basis_apply hh a) (Y'.basis hh a) (Y'.basis_apply hh a)
    (Y.linearIndependent_mkQ_symbol hh a) (Y'.linearIndependent_mkQ_symbol hh a)

/-- An element that kills the symbols of `F.N (a + 1)` kills those of `F.N a` after multiplication
by the symbols of the members of an adapted family in step `a`. -/
private theorem adicSymbolSpan_le_wedgeKer_mul (hh : F.N h = ⊥) (a : Fin h)
    {ω : ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)}
    (hω : I.adicSymbolSpan (F.N (a + 1)) ≤ ExteriorAlgebra.wedgeKer ω) :
    I.adicSymbolSpan (F.N a) ≤
      ExteriorAlgebra.wedgeKer (ω * ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) (Y.symbol a)) := by
  refine (Y.adicSymbolSpan_le hh a.isLt.le).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨b, j⟩, hb, rfl⟩
  obtain rfl | hb := (Fin.le_def.2 hb).eq_or_lt
  · exact ExteriorAlgebra.wedgeKer_le_wedgeKer_mul_left _ _
      (ExteriorAlgebra.mem_wedgeKer_ιMulti (Y.symbol a) j)
  · exact ExteriorAlgebra.wedgeKer_le_wedgeKer_mul_right _ _
      (hω (adicSymbolSpan_mono (F.antitone (Fin.lt_def.1 hb)) (Y.symbol_mem_adicSymbolSpan b j)))

/-- The exterior product of the classes of the members of an adapted family in one step, as an
element of the determinant of the graded piece. -/
noncomputable def wedge (a : Fin h) :
    projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1)) :=
  ⟨ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) fun j ↦ 1 ⊗ₜ Submodule.Quotient.mk (Y.elt a j), by
    let := Ideal.Quotient.field I
    rw [projectiveDeterminant_constantRank (r := Y.rank a) fun p ↦ by
      rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Y.finrank_eq a, Nat.cast_id]]
    exact ExteriorAlgebra.ιMulti_range _ _ ⟨_, rfl⟩⟩

/-- The value of `Ideal.Filtration.AdaptedFamily.wedge` in the exterior algebra. -/
@[simp]
theorem coe_wedge (a : Fin h) :
    (Y.wedge a : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a (a + 1))) =
      ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) fun j ↦ 1 ⊗ₜ Submodule.Quotient.mk (Y.elt a j) :=
  (rfl)

/-- The exterior products of the classes and of the symbols of two adapted families change by the
same scalar. -/
private theorem exists_tprod_wedge_eq_smul (hh : F.N h = ⊥) :
    ∃ t : A ⧸ I, PiTensorProduct.tprod (A ⧸ I) Y'.wedge =
        t • PiTensorProduct.tprod (A ⧸ I) Y.wedge ∧ Y'.symbolProd = t • Y.symbolProd := by
  choose t ht htσ using Y.exists_ιMulti_eq_smul Y' hh
  refine ⟨∏ a, t a, ?_, ?_⟩
  · have hw : Y'.wedge = fun a ↦ t a • Y.wedge a :=
      funext fun a ↦ Subtype.ext <| by
        have := ht a
        rwa [funext (Y.basis_apply hh a), funext (Y'.basis_apply hh a)] at this
    rw [hw, MultilinearMap.map_smul_univ]
    simp
  · have := mul_prod_ofFn_rev_eq_smul (S := fun a ↦ I.adicSymbolSpan (F.N a)) htσ
      (fun a ω hω ↦ Y.adicSymbolSpan_le_wedgeKer_mul hh a hω) (ω := 1) (by simp [hh])
    simpa only [one_mul, symbolProd] using this

/-- The product of the symbols is a nonzero element of the determinant line. -/
private theorem exists_adicDet_coe_eq_symbolProd (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    ∃ v : I.AdicDet M, (v : ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)) = Y.symbolProd ∧ v ≠ 0 := by
  let := Ideal.Quotient.field I
  have hli : LinearIndependent (A ⧸ I) fun k ↦
      (fun q : Σ a, Fin (Y.rank a) ↦ Y.symbol q.1 q.2) ((indexList Y.rank 0 h).get k) :=
    Y.linearIndependent_symbol.comp _ (List.nodup_iff_injective_get.1 (nodup_indexList _ _ _))
  obtain ⟨v, ξ, hv, hξ⟩ := exists_detLine_coe_eq_ιMulti_and_apply_eq_one
    ((finrank_eq_card_basis (Y.symbolBasis h₀ hh)).trans Y.length_indexList.symm) hli
  refine ⟨v, by rw [hv, symbolProd_eq, prod_map_ι_eq_ιMulti], fun h ↦ ?_⟩
  simp [h] at hξ

/-- The exterior product of the classes of the members of an adapted family in one step is not
zero. -/
theorem wedge_ne_zero (hh : F.N h = ⊥) (a : Fin h) : Y.wedge a ≠ 0 := by
  let := Ideal.Quotient.field I
  refine fun h₀ ↦ (exteriorPower.ιMulti_ne_zero_iff _).2 (Y.basis hh a).linearIndependent
    (Subtype.ext ?_)
  rw [exteriorPower.ιMulti_apply_coe, funext (Y.basis_apply hh a), ← coe_wedge, h₀,
    Submodule.coe_zero, Submodule.coe_zero]

end AdaptedFamily

/-- Two linear maps out of the determinant line of `F` agree if they agree on the tensor product of
nonzero elements of the determinants of the graded pieces. -/
theorem detLine_linearMap_ext {N : Type*} [AddCommMonoid N] [Module (A ⧸ I) N]
    {f g : F.detLine h →ₗ[A ⧸ I] N}
    {z : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1))}
    (hz : ∀ a, z a ≠ 0)
    (hfg : f (PiTensorProduct.tprod (A ⧸ I) z) = g (PiTensorProduct.tprod (A ⧸ I) z)) : f = g := by
  let := Ideal.Quotient.field I
  refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
  choose t ht using fun a : Fin h ↦ exists_smul_eq_of_finrank_eq_one
    (Invertible.finrank_eq_one (A ⧸ I) (projectiveDeterminant (A ⧸ I)
      (F.ReducedSubquotient a (a + 1)))) (hz a) (x a)
  obtain rfl : (fun a ↦ t a • z a) = x := funext ht
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.map_smul_univ, hfg]

/-- The tensor product of nonzero elements of the determinants of the graded pieces is not zero. -/
private theorem tprod_ne_zero_of_forall_ne_zero
    {z : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1))}
    (hz : ∀ a, z a ≠ 0) : (PiTensorProduct.tprod (A ⧸ I) z : F.detLine h) ≠ 0 := fun h₀ ↦ by
  let := Ideal.Quotient.field I
  have hid : (LinearMap.id : F.detLine h →ₗ[A ⧸ I] F.detLine h) = 0 :=
    detLine_linearMap_ext hz (by simp [h₀])
  have : Subsingleton (F.detLine h) := ⟨fun x y ↦ by
    simpa using (LinearMap.congr_fun hid x).trans (LinearMap.congr_fun hid y).symm⟩
  have h₁ : finrank (A ⧸ I) (F.detLine h) = 1 := Invertible.finrank_eq_one ..
  simp [finrank_zero_of_subsingleton] at h₁

/-- There is an isomorphism with the prescribed values on all adapted families. -/
private theorem exists_linearEquiv_forall_adaptedFamily (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    ∃ e : F.detLine h ≃ₗ[A ⧸ I] I.AdicDet M, ∀ Y : F.AdaptedFamily h,
      (e (PiTensorProduct.tprod (A ⧸ I) Y.wedge) : ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)) =
        Y.symbolProd := by
  let := Ideal.Quotient.field I
  obtain ⟨Y⟩ := nonempty_adaptedFamily h₀ hh
  obtain ⟨v, hv, hv₀⟩ := Y.exists_adicDet_coe_eq_symbolProd h₀ hh
  let b := FiniteDimensional.basisSingleton Unit (Invertible.finrank_eq_one (A ⧸ I) (F.detLine h)) _
    (tprod_ne_zero_of_forall_ne_zero (Y.wedge_ne_zero hh))
  let b' := FiniteDimensional.basisSingleton Unit (finrank_detLine (A ⧸ I) (I.AdicGraded M)) v hv₀
  have hb : b.equiv b' (.refl Unit) (PiTensorProduct.tprod (A ⧸ I) Y.wedge) = v := by
    have := b.equiv_apply () b' (.refl Unit)
    rwa [FiniteDimensional.basisSingleton_apply, FiniteDimensional.basisSingleton_apply] at this
  refine ⟨b.equiv b' (.refl Unit), fun Y' ↦ ?_⟩
  obtain ⟨t, ht, ht'⟩ := Y.exists_tprod_wedge_eq_smul Y' hh
  rw [ht, map_smul, hb, Submodule.coe_smul, hv, ht']

variable (F) in
/-- For `I` maximal, the determinant line of the first `h` steps of a filtration from `M` to `0` is
the determinant of the `I`-adic graded module of `M`, by exterior products of symbols, with the last
step first. -/
noncomputable def detLineAdicEquiv (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    F.detLine h ≃ₗ[A ⧸ I] I.AdicDet M :=
  (exists_linearEquiv_forall_adaptedFamily h₀ hh).choose

/-- The value of `Ideal.Filtration.detLineAdicEquiv` on an adapted family: the exterior products of
the classes in the graded pieces are sent to the exterior product of the symbols. -/
@[simp]
theorem coe_detLineAdicEquiv_tprod_wedge (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥)
    (Y : F.AdaptedFamily h) :
    (F.detLineAdicEquiv h₀ hh (PiTensorProduct.tprod (A ⧸ I) Y.wedge) :
      ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)) = Y.symbolProd :=
  (exists_linearEquiv_forall_adaptedFamily h₀ hh).choose_spec Y

/-- **The value on an adapted family**, for elements `x a` of the determinants of the graded pieces
that are the exterior products of the classes of the members `y a j`: it is the exterior product of
the symbols of the `y a j`, with the last step first. By `Ideal.Filtration.nonempty_adaptedFamily`
and `Ideal.Filtration.detLine_linearMap_ext` this determines `Ideal.Filtration.detLineAdicEquiv`. -/
theorem coe_detLineAdicEquiv_tprod (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) (Y : F.AdaptedFamily h)
    {x : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1))}
    (hx : ∀ a : Fin h, (x a : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a (a + 1))) =
      ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) fun j ↦ 1 ⊗ₜ Submodule.Quotient.mk (Y.elt a j)) :
    (F.detLineAdicEquiv h₀ hh (PiTensorProduct.tprod (A ⧸ I) x) :
        ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)) =
      (List.ofFn fun a : Fin h ↦ ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a.rev) fun j ↦
        I.adicSymbol (Y.deg a.rev j) ⟨(Y.elt a.rev j : M), Y.mem_adic a.rev j⟩).prod := by
  obtain rfl : Y.wedge = x := funext fun a ↦ Subtype.ext (by rw [Y.coe_wedge, hx])
  exact F.coe_detLineAdicEquiv_tprod_wedge h₀ hh Y

/-! ### Isomorphisms -/

section Congr

variable {M' : Type*} [AddCommGroup M'] [Module A M'] {G : I.Filtration M'}
  [G.HasFiniteProjectiveGradedPieces]

/-- The exterior products of the classes for the image of an adapted family. -/
private theorem AdaptedFamily.tprod_wedge_map (Y : F.AdaptedFamily h) (e : M ≃ₗ[A] M')
    (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) :
    PiTensorProduct.tprod (A ⧸ I) (Y.map e hG).wedge =
      detLineCongr e hG (PiTensorProduct.tprod (A ⧸ I) Y.wedge) := by
  rw [detLineCongr_tprod]
  refine congrArg _ (funext fun a ↦ Subtype.ext ?_)
  rw [coe_wedge, LinearEquiv.coe_projectiveDeterminantCongr_apply, coe_wedge,
    ExteriorAlgebra.map_apply_ιMulti]
  exact congrArg _ (funext fun j ↦ (reducedSubquotientCongr_tmul e _ _ 1 (Y.elt a j)).symm)

/-- **Naturality.** Transport of the determinant line along an isomorphism `e : M ≃ M'` that carries
the first `h` steps of `F` onto those of `G` commutes with the comparisons with the determinants of
the `I`-adic graded modules. -/
@[simp]
theorem detLineAdicEquiv_detLineCongr (e : M ≃ₗ[A] M') (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥)
    (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) (x : F.detLine h) :
    G.detLineAdicEquiv (h := h) (by simp [← hG 0 h.zero_le, hF₀]) (by simp [← hG h le_rfl, hFh])
        (detLineCongr e hG x) =
      I.adicDetCongr e (F.detLineAdicEquiv hF₀ hFh x) := by
  have hG₀ : G.N 0 = ⊤ := by simp [← hG 0 h.zero_le, hF₀]
  have hGh : G.N h = ⊥ := by simp [← hG h le_rfl, hFh]
  obtain ⟨Y⟩ := nonempty_adaptedFamily hF₀ hFh
  suffices H : (detLineCongr e hG ≪≫ₗ G.detLineAdicEquiv hG₀ hGh).toLinearMap =
      (F.detLineAdicEquiv hF₀ hFh ≪≫ₗ I.adicDetCongr e).toLinearMap from
    LinearMap.congr_fun H x
  refine detLine_linearMap_ext (Y.wedge_ne_zero hFh) (Subtype.ext ?_)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  rw [← Y.tprod_wedge_map e hG, coe_detLineAdicEquiv_tprod_wedge, Y.symbolProd_map,
    LinearEquiv.coe_detLineCongr, coe_detLineAdicEquiv_tprod_wedge]

end Congr

/-! ### Refinement -/

section Refinement

namespace AdaptedFamily

/-- The product over one step is the exterior product of the classes in the graded piece. -/
private theorem coe_wedge_eq_segProd (Y : F.AdaptedFamily h) (c : Fin h) :
    (Y.wedge c : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient c (c + 1))) =
      Y.segProd c (c + 1) := by
  rw [segProd, indexList_succ _ le_rfl c.isLt, indexList_self, List.append_nil, List.map_ofFn,
    coe_wedge, ExteriorAlgebra.ιMulti_apply]
  simp [Function.comp_def, cls]

/-- The rank of a subquotient killed by `I` is the number of members of an adapted family in its
steps. -/
private theorem finrank_reducedSubquotient_eq (Y : F.AdaptedFamily h) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ h) (hI : I • F.N a ≤ F.N b) :
    finrank (A ⧸ I) (F.ReducedSubquotient a b) = (indexList Y.rank a b).length := by
  let := Ideal.Quotient.field I
  induction b, hab using Nat.le_induction with
  | base => simp [indexList_self, finrank_zero_of_subsingleton]
  | succ b hab ih =>
    rw [Function.Exact.finrank_eq_add
      (exact_reducedSubquotientInclusion_projection hab b.le_succ)
      (reducedSubquotientInclusion_injective hab hI) (reducedSubquotientProjection_surjective a _),
      ih (b.le_succ.trans hb) (hI.trans (F.mono b)), indexList_succ _ hab hb, List.length_append,
      List.length_ofFn, Y.finrank_eq ⟨b, hb⟩]

/-- If the first `h` steps of `G` are the steps `s 0 ≤ s 1 ≤ ⋯ ≤ s h` of `F`, a family adapted to
`F` becomes adapted to `G` by joining the members in the steps from `s i` to `s (i + 1)`, starting
with the last step. -/
private noncomputable def join (Y : F.AdaptedFamily (s h)) (hs : ∀ i < h, s i ≤ s (i + 1))
    (hF : ∀ i ≤ h, G.N i = F.N (s i)) : G.AdaptedFamily h where
  rank i := (indexList Y.rank (s i) (s (i + 1))).length
  elt i k := ⟨Y.elt _ ((indexList Y.rank (s i) (s (i + 1))).get k).2,
    (hF i i.isLt.le).ge (F.antitone ((mem_indexList_iff _).1 (List.get_mem _ k)).1
      (Y.elt _ _).property)⟩
  deg i k := Y.deg _ ((indexList Y.rank (s i) (s (i + 1))).get k).2
  finrank_eq i := by
    rw [← Y.finrank_reducedSubquotient_eq (hs i i.isLt)
      (monotoneOn_Iic_of_forall_le_succ hs i.isLt Set.self_mem_Iic i.isLt)
      (smul_N_le_of_refinement (hF i i.isLt.le) (hF (i + 1) i.isLt))]
    exact (reducedSubquotientCongr G F (.refl A M) (by simpa using hF i i.isLt.le)
      (by simpa using hF (i + 1) i.isLt)).finrank_eq
  mem_adic i k := Y.mem_adic _ _
  linearIndependent_symbol := Y.linearIndependent_symbol.comp
    (fun q : Σ i : Fin h, Fin (indexList Y.rank (s i) (s (i + 1))).length ↦
      (indexList Y.rank (s q.1) (s (q.1 + 1))).get q.2) (injective_get_indexList Y.rank hs)

/-- Joining steps does not change the product of the symbols. -/
private theorem symbolProd_join (Y : F.AdaptedFamily (s h))
    (hs : ∀ i < h, s i ≤ s (i + 1)) (h₀ : s 0 = 0) (hF : ∀ i ≤ h, G.N i = F.N (s i)) :
    (Y.join hs hF).symbolProd = Y.symbolProd := by
  rw [symbolProd_eq Y]
  refine prod_ofFn_rev_eq (P := fun i ↦ ((indexList Y.rank 0 (s i)).map fun q ↦
      ExteriorAlgebra.ι (A ⧸ I) (Y.symbol q.1 q.2)).prod)
    (B := fun i ↦ ExteriorAlgebra.ιMulti (A ⧸ I) ((Y.join hs hF).rank i) ((Y.join hs hF).symbol i))
    (by simp [h₀, indexList]) fun i ↦ ?_
  rw [indexList_append _ (Nat.zero_le _) (hs i i.isLt)
    (monotoneOn_Iic_of_forall_le_succ hs i.isLt Set.self_mem_Iic i.isLt), List.map_append,
    List.prod_append, prod_map_ι_eq_ιMulti (indexList Y.rank (s i) (s (i + 1)))]
  -- The members of the joined family are listed by definition of `join`.
  rfl

variable [G.HasFiniteProjectiveGradedPieces]

/-- Refinement sends the tensor product of the exterior products for the joined family to that for
the original family. -/
private theorem detLineRefineOfEqZero_tprod_wedge_join (Y : F.AdaptedFamily (s h))
    (hs : ∀ i < h, s i ≤ s (i + 1)) (h₀ : s 0 = 0) (hF : ∀ i ≤ h, G.N i = F.N (s i)) :
    detLineRefineOfEqZero hs hF h₀ (PiTensorProduct.tprod (A ⧸ I) (Y.join hs hF).wedge) =
      PiTensorProduct.tprod (A ⧸ I) Y.wedge := by
  have : IsEmpty (Fin (s 0)) := by rw [h₀]; infer_instance
  obtain ⟨x, hx⟩ := exists_forall_fin_eq
    (β := fun c ↦ projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient c (c + 1))) Y.wedge
  obtain ⟨z, hz⟩ := exists_forall_fin_eq
    (β := fun i ↦ projectiveDeterminant (A ⧸ I) (G.ReducedSubquotient i (i + 1)))
    (Y.join hs hF).wedge
  rw [← funext hx, ← funext hz, detLineRefineOfEqZero_apply,
    ← Y.detLineRefine_tprod_tmul_tprod (x := x) (z := z) (fun c hc ↦ ?_) hs hF le_rfl fun i hi ↦ ?_]
  · exact congrArg (fun y ↦ detLineRefine hs hF (PiTensorProduct.tprod (A ⧸ I) y ⊗ₜ _))
      (Subsingleton.elim _ _)
  · rw [hx ⟨c, hc⟩, coe_wedge_eq_segProd]
  · rw [hz ⟨i, hi⟩, coe_wedge, ExteriorAlgebra.map_apply_ιMulti, segProd, prod_map_ι_eq_ιMulti]
    refine congrArg _ (funext fun k ↦ ?_)
    rw [cls, dite_eq_left ((mem_indexList_iff _).1 (List.get_mem _ k)).1]
    exact reducedSubquotientCongr_tmul (.refl A M) _ _ 1 ((Y.join hs hF).elt ⟨i, hi⟩ k)

end AdaptedFamily

/-- **Invariance under refinement.** If the first `h` steps of `F` are the steps
`0 = s 0 ≤ s 1 ≤ ⋯ ≤ s h` of `G`, the identification of the determinant lines of `F` and `G` by
`Ideal.Filtration.detLineRefineOfEqZero` commutes with the comparisons with the determinant of the
`I`-adic graded module. This is not a `simp` lemma, as `simp` rewrites
`Ideal.Filtration.detLineRefineOfEqZero` by `Ideal.Filtration.detLineRefine`. -/
theorem detLineAdicEquiv_detLineRefineOfEqZero [G.HasFiniteProjectiveGradedPieces]
    (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) (hs : ∀ i < h, s i ≤ s (i + 1)) (h₀ : s 0 = 0)
    (hF : ∀ i ≤ h, F.N i = G.N (s i)) (x : F.detLine h) :
    G.detLineAdicEquiv (h := s h) (by rw [← h₀, ← hF 0 h.zero_le, hF₀])
        (by rw [← hF h le_rfl, hFh]) (detLineRefineOfEqZero hs hF h₀ x) =
      F.detLineAdicEquiv hF₀ hFh x := by
  have hG₀ : G.N 0 = ⊤ := by rw [← h₀, ← hF 0 h.zero_le, hF₀]
  have hGh : G.N (s h) = ⊥ := by rw [← hF h le_rfl, hFh]
  obtain ⟨Y⟩ := nonempty_adaptedFamily hG₀ hGh
  suffices H : (detLineRefineOfEqZero hs hF h₀ ≪≫ₗ G.detLineAdicEquiv hG₀ hGh).toLinearMap =
      (F.detLineAdicEquiv hF₀ hFh).toLinearMap from LinearMap.congr_fun H x
  refine detLine_linearMap_ext ((Y.join hs hF).wedge_ne_zero hFh) (Subtype.ext ?_)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  rw [Y.detLineRefineOfEqZero_tprod_wedge_join hs h₀ hF, coe_detLineAdicEquiv_tprod_wedge,
    coe_detLineAdicEquiv_tprod_wedge, Y.symbolProd_join hs h₀ hF]

end Refinement

end Ideal.Filtration

namespace Ideal.DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} [I.IsMaximal] {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  {M : Type*} [AddCommGroup M] [Module A M]

/-- The determinant line of a Demazure filtration of `M` for a maximal ideal `I` is the determinant
of the `I`-adic graded module of `M`. -/
noncomputable abbrev detLineAdicEquiv (F : I.DemazureFiltration μ M) :
    F.detLine ≃ₗ[A ⧸ I] I.AdicDet M :=
  F.toFiltration.detLineAdicEquiv F.N_zero F.N_sup_eq_bot

end Ideal.DemazureFiltration
