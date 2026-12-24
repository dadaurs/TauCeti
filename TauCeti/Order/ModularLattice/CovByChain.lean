/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ModularLattice

/-!
# Saturated chains in semimodular lattices

A *saturated chain* of length `n` from `a` to `b` in a partial order is a sequence
`a = f 0 ⋖ f 1 ⋖ ⋯ ⋖ f n = b` (`TauCeti.IsCovByChain`). In a semimodular lattice, two saturated
chains from `a` to `b` of the same length can be connected by saturated chains, such that each one
differs from the next one in at most one step. The proof follows that of the Jordan–Hölder theorem:
if the chains begin with `a ⋖ x` and `a ⋖ y`, where `x ≠ y`, one passes through two chains which
begin with `a ⋖ x ⋖ x ⊔ y` and `a ⋖ y ⋖ x ⊔ y` and continue in the same way.

The number of intermediate chains and the positions of the changed steps can be chosen to depend
only on `n`. So the statement is proved for families of pairs of chains, indexed by an arbitrary
type, in possibly different lattices (`TauCeti.IsCovByChain.reflTransGen`): all chains of a family
are changed at the same position. For the lattices of submodules of modules of finite length, this
connects two families of complete flags.

## Main definitions

* `TauCeti.IsCovByChain`: saturated chains of a given length between given elements.

## Main results

* `CovBy.covBy_sup_of_ne`: in a semimodular lattice, two different elements which cover the same
  element are covered by their supremum.
* `TauCeti.IsCovByChain.exists_of_covBy`: in a semimodular lattice, if there is a saturated chain
  of length `n + 1` from `a` to `b`, there is one of length `n` from any `c ≤ b` covering `a`.
* `TauCeti.IsCovByChain.reflTransGen`: families of saturated chains are connected by changes of
  one step.

## Implementation notes

Saturated chains of length `n` from `a` to `b` are also the series
`s : RelSeries {(x, y) : α × α | x ⋖ y}` with `s.length = n`, `s.head = a` and `s.last = b`, as in
`Order.krullDim_Icc_eq_length_of_covBy`. A sequence `f` with `TauCeti.IsCovByChain f n a b` is such
a series extended by the constant value `b`. Sequences on `ℕ` are used here because the main result
compares the members with the same index of chains in different lattices. The members of a
`RelSeries` are indexed by `Fin (s.length + 1)`, which depends on the series, so this would require
casts along equalities of lengths. Moreover, the steps of a filtration are indexed by `ℕ` as well.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed. (2012), Section 3.3, for
  semimodular lattices.
-/

public section

/-- In a semimodular lattice, two different elements which cover `a` are covered by their
supremum. This is stated for the first of them; for the second one, exchange the two and use
`sup_comm`. -/
theorem CovBy.covBy_sup_of_ne {α : Type*} [Lattice α] [IsWeakUpperModularLattice α] {a b c : α}
    (hb : a ⋖ b) (hc : a ⋖ c) (h : b ≠ c) : b ⋖ b ⊔ c := by
  have hinf := hb.wcovBy.inf_eq hc.wcovBy h
  exact covBy_sup_of_inf_covBy_of_inf_covBy_left (hinf ▸ hb) (hinf ▸ hc)

namespace TauCeti

section PartialOrder

variable {α : Type*} [PartialOrder α] {f : ℕ → α} {n : ℕ} {a b c : α}

/-- The sequence `f` is a saturated chain `a = f 0 ⋖ f 1 ⋖ ⋯ ⋖ f n = b` of length `n` from `a` to
`b`. The values after `f n` are required to be `b`, so that `f` is determined by the chain.

Thus `f` is a series `RelSeries {(x, y) : α × α | x ⋖ y}` of length `n` with head `a` and last
element `b`, extended by the constant value `b`. In contrast to such series, chains of length `n`
in different lattices have the same index type `ℕ`, which is also that of the steps of a
filtration. -/
structure IsCovByChain (f : ℕ → α) (n : ℕ) (a b : α) : Prop where
  /-- The chain starts at `a`. -/
  zero : f 0 = a
  /-- Each step covers the previous one. -/
  covBy : ∀ k < n, f k ⋖ f (k + 1)
  /-- The sequence is constant from the end of the chain on. -/
  eq_of_le : ∀ k, n ≤ k → f k = b

namespace IsCovByChain

/-- A saturated chain is monotone. -/
theorem monotone (hf : IsCovByChain f n a b) : Monotone f := monotone_nat_of_le_succ fun k ↦ by
  obtain hk | hk := lt_or_ge k n
  · exact (hf.covBy k hk).le
  · rw [hf.eq_of_le k hk, hf.eq_of_le _ (hk.trans k.le_succ)]

/-- The members of a saturated chain are bounded by its end. -/
theorem le (hf : IsCovByChain f n a b) (k : ℕ) : f k ≤ b :=
  (hf.monotone (le_max_right n k)).trans (hf.eq_of_le _ (le_max_left n k)).le

/-- A saturated chain of length zero is constant. -/
theorem zero_iff : IsCovByChain f 0 a b ↔ a = b ∧ ∀ k, f k = b :=
  ⟨fun hf ↦ ⟨hf.zero.symm.trans (hf.eq_of_le 0 le_rfl), fun k ↦ hf.eq_of_le k k.zero_le⟩,
    fun ⟨h, hf⟩ ↦ ⟨(hf 0).trans h.symm, by simp, fun k _ ↦ hf k⟩⟩

/-- The rest of a saturated chain after its first step is a saturated chain. -/
theorem tail (hf : IsCovByChain f (n + 1) a b) : IsCovByChain (fun k ↦ f (k + 1)) n (f 1) b :=
  ⟨rfl, fun k hk ↦ hf.covBy (k + 1) (by omega), fun k hk ↦ hf.eq_of_le _ (by omega)⟩

/-- An element covered by the beginning of a saturated chain can be put in front of it. -/
theorem cons (hf : IsCovByChain f n c b) (h : a ⋖ c) :
    IsCovByChain (fun k ↦ k.casesOn a f) (n + 1) a b where
  zero := rfl
  covBy
    | 0, _ => by simpa [hf.zero] using h
    | k + 1, hk => hf.covBy k (by omega)
  eq_of_le
    | k + 1, hk => hf.eq_of_le k (by omega)

end IsCovByChain

end PartialOrder

namespace IsCovByChain

section Lattice

variable {α : Type*} [Lattice α] [IsWeakUpperModularLattice α] {f g : ℕ → α} {n : ℕ} {a b c : α}

/-- In a semimodular lattice, if there is a saturated chain of length `n + 1` from `a` to `b`, then
there is a saturated chain of length `n` to `b` from every `c ≤ b` which covers `a`. -/
theorem exists_of_covBy (hf : IsCovByChain f (n + 1) a b) (hac : a ⋖ c) (hcb : c ≤ b) :
    ∃ g, IsCovByChain g n c b := by
  induction n generalizing a c f with
  | zero =>
    have hab : a ⋖ b := by simpa [hf.zero, hf.eq_of_le 1 le_rfl] using hf.covBy 0 one_pos
    exact ⟨fun _ ↦ b, zero_iff.2 ⟨(hab.eq_or_eq hac.le hcb).resolve_left hac.ne', fun _ ↦ rfl⟩⟩
  | succ n ih =>
    have hx : a ⋖ f 1 := hf.zero ▸ hf.covBy 0 (by omega)
    obtain rfl | hne := eq_or_ne (f 1) c
    · exact ⟨_, hf.tail⟩
    · obtain ⟨g, hg⟩ := ih hf.tail (hx.covBy_sup_of_ne hac hne) (sup_le (hf.le 1) hcb)
      exact ⟨_, hg.cons (sup_comm c _ ▸ hac.covBy_sup_of_ne hx hne.symm)⟩

/-- Two saturated chains of the same length from `a` to `b` in a semimodular lattice begin with
`a ⋖ f 1` and `a ⋖ g 1`. These beginnings can be extended to saturated chains which agree from their
second step on. -/
private theorem exists_eq_of_ne_zero (hf : IsCovByChain f (n + 1) a b)
    (hg : IsCovByChain g (n + 1) a b) :
    ∃ f' g', IsCovByChain f' n (f 1) b ∧ IsCovByChain g' n (g 1) b ∧ ∀ k ≠ 0, f' k = g' k := by
  obtain h | hne := eq_or_ne (f 1) (g 1)
  · exact ⟨_, _, hf.tail, h ▸ hf.tail, fun _ _ ↦ rfl⟩
  have hx : a ⋖ f 1 := hf.zero ▸ hf.covBy 0 (by omega)
  have hy : a ⋖ g 1 := hg.zero ▸ hg.covBy 0 (by omega)
  obtain _ | n := n
  · exact absurd ((hf.eq_of_le 1 le_rfl).trans (hg.eq_of_le 1 le_rfl).symm) hne
  obtain ⟨e, he⟩ := hf.tail.exists_of_covBy (hx.covBy_sup_of_ne hy hne)
    (sup_le (hf.le 1) (hg.le 1))
  refine ⟨_, _, he.cons (hx.covBy_sup_of_ne hy hne),
    he.cons (sup_comm (g 1) _ ▸ hy.covBy_sup_of_ne hx hne.symm), fun k hk ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rfl

end Lattice

/-- **Saturated chains are connected.** Let `α i` be semimodular lattices, and `f i` and `g i`
saturated chains of length `n` in `α i` with the same beginning and the same end. Then the family
`f` is connected with the family `g` by families of such chains, each of which arises from the
previous one by a change of the `j`-th step, for some `j` which does not depend on `i`. -/
theorem reflTransGen {ι : Type*} {α : ι → Type*} [∀ i, Lattice (α i)]
    [∀ i, IsWeakUpperModularLattice (α i)] {n : ℕ} {a b : ∀ i, α i}
    (f g : ∀ i, {f : ℕ → α i // IsCovByChain f n (a i) (b i)}) :
    Relation.ReflTransGen (fun f g ↦ ∃ j, ∀ i, ∀ k ≠ j, (f i).val k = (g i).val k) f g := by
  -- Two families of chains are adjacent if they differ in one step at most.
  let r {n : ℕ} {a : ∀ i, α i} (f g : ∀ i, {f : ℕ → α i // IsCovByChain f n (a i) (b i)}) : Prop :=
    ∃ j, ∀ i, ∀ k ≠ j, (f i).val k = (g i).val k
  induction n generalizing a with
  | zero =>
    obtain rfl : f = g := funext fun i ↦ Subtype.ext <| funext fun k ↦
      ((f i).property.eq_of_le k k.zero_le).trans ((g i).property.eq_of_le k k.zero_le).symm
    exact .refl
  | succ n ih =>
    -- Connected families of chains of length `n` remain connected after extension by the `a i`.
    let cons {x : ∀ i, α i} (hx : ∀ i, a i ⋖ x i)
      (e : ∀ i, {e : ℕ → α i // IsCovByChain e n (x i) (b i)}) (i) :
        {e : ℕ → α i // IsCovByChain e (n + 1) (a i) (b i)} := ⟨_, (e i).property.cons (hx i)⟩
    have hcons {x : ∀ i, α i} (hx : ∀ i, a i ⋖ x i)
        (e e' : ∀ i, {e : ℕ → α i // IsCovByChain e n (x i) (b i)}) :
        Relation.ReflTransGen r (cons hx e) (cons hx e') :=
      (ih e e').lift _ fun _ _ ⟨j, hj⟩ ↦ ⟨j + 1, fun i k hk ↦ by
        cases k with
        | zero => rfl
        | succ k => exact hj i k (by omega)⟩
    have hcov (f : ∀ i, {f : ℕ → α i // IsCovByChain f (n + 1) (a i) (b i)}) (i) :
        a i ⋖ (f i).val 1 := by
      simpa only [(f i).property.zero] using (f i).property.covBy 0 (by omega)
    have htail (f : ∀ i, {f : ℕ → α i // IsCovByChain f (n + 1) (a i) (b i)}) :
        cons (hcov f) (fun i ↦ ⟨_, (f i).property.tail⟩) = f :=
      funext fun i ↦ Subtype.ext <| funext fun
        | 0 => (f i).property.zero.symm
        | _ + 1 => rfl
    choose f' g' hf' hg' h using fun i ↦ (f i).property.exists_eq_of_ne_zero (g i).property
    have hf := hcons (hcov f) (fun i ↦ ⟨_, (f i).property.tail⟩) fun i ↦ ⟨_, hf' i⟩
    have hg := hcons (hcov g) (fun i ↦ ⟨_, hg' i⟩) fun i ↦ ⟨_, (g i).property.tail⟩
    rw [htail] at hf hg
    refine (hf.tail ⟨1, fun i k hk ↦ ?_⟩).trans hg
    cases k with
    | zero => rfl
    | succ k => exact h i k (by omega)

end IsCovByChain

end TauCeti
