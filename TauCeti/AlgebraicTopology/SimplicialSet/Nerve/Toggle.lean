/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Set.Card

/-!
# Pairings on the nerve of a partial order

Let `P` be a partial order and `A` a subcomplex of its nerve. The nondegenerate simplices of the
nerve are the finite nonempty chains of `P`. Suppose that every chain `T` which is not in `A` is
given an element `t T`, comparable to all elements of `T`, such that adding `t T` to `T` or removing
it from `T` gives a chain which is not in `A` and to which the same element is assigned
(`SSet.nerve.Toggle`). Then the chains outside `A` come in pairs `T ⊆ T ∪ {t T}` with `t T ∉ T`, and
under a condition on a rank function this is a regular pairing in the sense of Moss
(`SSet.nerve.Toggle.pairingCore`): the nerve is obtained from `A` by filling the horns of the chains
`T ∋ t T` opposite to the vertex `t T`.

This is the analogue for simplicial sets of an acyclic matching given by an element in discrete
Morse theory.

## References

* S. Moss, *Another approach to the Kan-Quillen model structure*, J. Homotopy Relat. Struct. 15
  (2020).
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.nerve

variable {P : Type u} [PartialOrder P]

/-- A nondegenerate simplex of the nerve of a partial order is determined by its set of
vertices. -/
lemma mk_eq_mk_of_range_eq {n m : ℕ} {x : (nerve P) _⦋n⦌} {y : (nerve P) _⦋m⦌}
    (hx : StrictMono x.obj) (hy : StrictMono y.obj) (h : Set.range x.obj = Set.range y.obj) :
    S.mk x = S.mk y := by
  let x' : (nerve P).N := N.mk x ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x).2 hx)
  let y' : (nerve P).N := N.mk y ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono y).2 hy)
  exact congrArg N.toS (N.subcomplex_injective (x := x') (y := y')
    (le_antisymm ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x y).2 h.le)
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff y x).2 h.ge)))

lemma range_eq_of_mk_eq_mk {n m : ℕ} {x : (nerve P) _⦋n⦌} {y : (nerve P) _⦋m⦌}
    (h : S.mk x = S.mk y) : Set.range x.obj = Set.range y.obj :=
  congrArg (fun s : (nerve P).S ↦
    Set.range (Functor.obj (C := Fin (s.dim + 1)) (D := P) s.simplex)) h

lemma ncard_range {n : ℕ} {x : (nerve P) _⦋n⦌} (hx : StrictMono x.obj) :
    (Set.range x.obj).ncard = n + 1 := by
  rw [Set.ncard_range_of_injective hx.injective, Nat.card_fin]

/-- A finite nonempty chain is the set of vertices of a nondegenerate simplex. -/
lemma exists_strictMono_range_eq {n : ℕ} {T : Set P} (hT : IsChain (· < ·) T)
    (h : T.ncard = n + 1) : ∃ x : (nerve P) _⦋n⦌, StrictMono x.obj ∧ Set.range x.obj = T := by
  classical
  have : Finite T := Set.finite_of_ncard_ne_zero (by omega)
  have := Fintype.ofFinite T
  let := hT.linearOrder
  let e : Fin (n + 1) ≃o T := Fintype.orderIsoFinOfCardEq T (by
    rw [← h, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card])
  have he : StrictMono fun i ↦ (e i).val := fun i j hij ↦ e.strictMono hij
  refine ⟨he.monotone.functor, he, ?_⟩
  ext a
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩

lemma isChain_range {n : ℕ} {x : (nerve P) _⦋n⦌} (hx : StrictMono x.obj) :
    IsChain (· < ·) (Set.range x.obj) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inl (hx h)
  · exact (hij rfl).elim
  · exact .inr (hx h)

lemma strictMono_δ {n : ℕ} {x : (nerve P) _⦋n + 1⦌} (hx : StrictMono x.obj) (i : Fin (n + 2)) :
    StrictMono ((nerve P).δ i x).obj :=
  fun _ _ h ↦ hx (Fin.strictMono_succAbove i h)

lemma range_δ {n : ℕ} {x : (nerve P) _⦋n + 1⦌} (hx : StrictMono x.obj) (i : Fin (n + 2)) :
    Set.range ((nerve P).δ i x).obj = Set.range x.obj \ {x.obj i} := by
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨_, rfl⟩, fun h ↦ Fin.succAbove_ne i j (hx.injective h)⟩
  · rintro ⟨⟨j, rfl⟩, hj⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (y := i) (x := j) fun h ↦ hj (congrArg x.obj h)
    exact ⟨k, rfl⟩

/-- A rule which adds an element `t T` to, or removes it from, every finite chain `T` which is not
in the subcomplex `A`. -/
structure Toggle (A : (nerve P).Subcomplex) where
  /-- The chains which are not in `A`. -/
  Out : Set P → Prop
  notMem_iff {n : ℕ} (x : (nerve P) _⦋n⦌) : x ∉ A.obj _ ↔ Out (Set.range x.obj)
  /-- The element which is added or removed. -/
  t : Set P → P
  isChain_insert {T : Set P} (hT : IsChain (· < ·) T) (h : Out T) : IsChain (· < ·) (insert (t T) T)
  out_insert {T : Set P} (hT : IsChain (· < ·) T) (h : Out T) : Out (insert (t T) T)
  t_insert {T : Set P} (hT : IsChain (· < ·) T) (h : Out T) : t (insert (t T) T) = t T
  out_diff {T : Set P} (hT : IsChain (· < ·) T) (h : Out T) (ht : t T ∈ T) : Out (T \ {t T})
  t_diff {T : Set P} (hT : IsChain (· < ·) T) (h : Out T) (ht : t T ∈ T) : t (T \ {t T}) = t T
  nonempty {T : Set P} (hT : IsChain (· < ·) T) (h : Out T) : T.Nonempty
  /-- A rank function which shows that the simplices can be attached successively. -/
  rank : Set P → ℕ
  rank_lt {T U : Set P} (hU : IsChain (· < ·) U) (hOT : Out T) (hOU : Out U)
    (hT : t T ∉ T) (hU' : t U ∈ U) (hTU : T ⊆ U) (hne : T ≠ U \ {t U})
    (hcard : T.ncard + 1 = U.ncard) : rank T < rank (U \ {t U})

namespace Toggle

variable {A : (nerve P).Subcomplex} (τ : Toggle A)

/-- The chains containing the element which they toggle. -/
structure Index where
  /-- One less than the dimension of the simplex. -/
  dim : ℕ
  /-- The simplex of the nerve given by the chain. -/
  simplex : (nerve P) _⦋dim + 1⦌
  strictMono : StrictMono simplex.obj
  out : τ.Out (Set.range simplex.obj)
  mem : τ.t (Set.range simplex.obj) ∈ Set.range simplex.obj

variable {τ}

/-- The position of the toggled element. -/
noncomputable def Index.index (s : τ.Index) : Fin (s.dim + 2) := s.mem.choose

lemma Index.obj_index (s : τ.Index) : s.simplex.obj s.index = τ.t (Set.range s.simplex.obj) :=
  s.mem.choose_spec

lemma Index.range_δ (s : τ.Index) : Set.range ((nerve P).δ s.index s.simplex).obj =
    Set.range s.simplex.obj \ {τ.t (Set.range s.simplex.obj)} := by
  rw [nerve.range_δ s.strictMono, s.obj_index]

lemma Index.ext_of_range {s s' : τ.Index}
    (h : Set.range s.simplex.obj = Set.range s'.simplex.obj) : s = s' := by
  have H := mk_eq_mk_of_range_eq s.strictMono s'.strictMono h
  obtain ⟨d, x, hx, _, _⟩ := s
  obtain ⟨d', x', hx', _, _⟩ := s'
  obtain rfl : d = d' := Nat.succ.inj (congrArg S.dim H)
  obtain rfl : x = x' := by simpa using H
  rfl

lemma insert_t_sdiff {T : Set P} (ht : τ.t T ∈ T) : insert (τ.t T) (T \ {τ.t T}) = T := by
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ht]

lemma Index.range_eq_of_diff_eq {s s' : τ.Index}
    (h : Set.range s.simplex.obj \ {τ.t (Set.range s.simplex.obj)} =
      Set.range s'.simplex.obj \ {τ.t (Set.range s'.simplex.obj)}) : s = s' := by
  refine ext_of_range ?_
  have e : τ.t (Set.range s.simplex.obj) = τ.t (Set.range s'.simplex.obj) := by
    rw [← τ.t_diff (isChain_range s.strictMono) s.out s.mem, h,
      τ.t_diff (isChain_range s'.strictMono) s'.out s'.mem]
  rw [← insert_t_sdiff s.mem, h, e, insert_t_sdiff s'.mem]

variable (τ)

/-- The pairing of the simplices not in `A` which matches the chains `T ∌ t T` with the chains
`T ∪ {t T}`. -/
@[simps ι dim simplex index]
noncomputable def pairingCore : A.PairingCore where
  ι := τ.Index
  dim s := s.dim
  simplex s := s.simplex
  index s := s.index
  nonDegenerate₁ s := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 s.strictMono
  nonDegenerate₂ s :=
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 (strictMono_δ s.strictMono _)
  notMem₁ s := (τ.notMem_iff _).2 s.out
  notMem₂ s := (τ.notMem_iff _).2 (by
    rw [s.range_δ]
    exact τ.out_diff (isChain_range s.strictMono) s.out s.mem)
  injective_type₁' h := Index.ext_of_range (range_eq_of_mk_eq_mk h)
  injective_type₂' {s s'} h := Index.range_eq_of_diff_eq (by
    rw [← s.range_δ, ← s'.range_δ]
    exact range_eq_of_mk_eq_mk h)
  type₁_ne_type₂' s s' h := by
    have h' := range_eq_of_mk_eq_mk h
    rw [s'.range_δ] at h'
    have hs := s.mem
    rw [h', τ.t_diff (isChain_range s'.strictMono) s'.out s'.mem] at hs
    exact hs.2 rfl
  surjective' x := by
    obtain ⟨n, x, hx, hxA, rfl⟩ : ∃ (n : ℕ) (y : (nerve P) _⦋n⦌) (hy : _) (hyA : _),
        x = Subcomplex.N.mk y hy hyA := ⟨_, _, x.nonDegenerate, x.notMem, rfl⟩
    rw [PartialOrder.mem_nerve_nonDegenerate_iff_strictMono] at hx
    rw [τ.notMem_iff] at hxA
    have hc := isChain_range hx
    by_cases ht : τ.t (Set.range x.obj) ∈ Set.range x.obj
    · obtain _ | n := n
      · obtain ⟨a, ha, hne⟩ := τ.nonempty (hc.mono Set.sdiff_subset) (τ.out_diff hc hxA ht)
        obtain ⟨i, rfl⟩ := ha
        obtain ⟨j, hj⟩ := ht
        exact (hne (hj ▸ congrArg x.obj (Subsingleton.elim (α := Fin 1) i j))).elim
      · exact ⟨⟨n, x, hx, hxA, ht⟩, .inl rfl⟩
    · obtain ⟨y, hy, hyr⟩ := exists_strictMono_range_eq (n := n + 1) (τ.isChain_insert hc hxA)
        (by rw [Set.ncard_insert_of_notMem ht (Set.finite_range _), ncard_range hx])
      have e := τ.t_insert hc hxA
      let s : τ.Index := ⟨n, y, hy, hyr ▸ τ.out_insert hc hxA, by
        rw [hyr, e]
        exact Set.mem_insert _ _⟩
      refine ⟨s, .inr (mk_eq_mk_of_range_eq hx (strictMono_δ hy _) ?_)⟩
      rw [s.range_δ]
      change _ = Set.range y.obj \ {τ.t (Set.range y.obj)}
      rw [hyr, e, Set.insert_sdiff_self_of_notMem ht]

instance : τ.pairingCore.IsRegular := by
  refine Subcomplex.PairingCore.WeakRankFunction.isRegular (α := ℕ)
    { rank := fun s ↦ τ.rank (Set.range s.simplex.obj \ {τ.t (Set.range s.simplex.obj)})
      lt := fun {s s'} h hd ↦ ?_ }
  have hs := isChain_range s.strictMono
  have hle : Set.range ((nerve P).δ s.index s.simplex).obj ⊆ Set.range s'.simplex.obj :=
    (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).1 h.2.le
  rw [s.range_δ] at hle
  refine τ.rank_lt (isChain_range s'.strictMono) (τ.out_diff hs s.out s.mem) s'.out ?_ s'.mem hle
    (fun h' ↦ h.1 (Index.range_eq_of_diff_eq h')) ?_
  · rw [τ.t_diff hs s.out s.mem]
    exact fun h ↦ h.2 rfl
  · rw [Set.ncard_sdiff_singleton_add_one s.mem (Set.finite_range _), ncard_range s.strictMono,
      ncard_range s'.strictMono]
    exact congrArg (· + 2) hd

end Toggle

end SSet.nerve
