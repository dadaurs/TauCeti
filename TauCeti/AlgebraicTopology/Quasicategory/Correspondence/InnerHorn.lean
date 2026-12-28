/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.OuterHorn

/-!
# Inner horns of interval diagrams

Let `0 < k < n`. A map from the horn `Λ[n, k]` to the simplicial set of correspondences in `C` is a
diagram in `C` on the chains of intervals in `{0, …, n}` whose endpoints omit an element other than
`k`. If `C ⟶ S` is an inner fibration, such a diagram extends to all chains of intervals, over a
given diagram in `S`, provided that it is also given on the edge from `[0, n]` to `[0, k]` and that
the edges which decrease the upper endpoint of an interval are sent to Cartesian edges
(`SSet.corr.exists_lift_innerHorn`).

For the proof, the missing chains are matched in pairs (`SSet.corr.innerToggle`). Let `i` be the
largest lower endpoint of an interval in the chain whose upper endpoint is larger than `k`. If
`i ≤ k`, add or remove `[i, k]`. Otherwise add or remove `[k, j]`, where `j` is the largest upper
endpoint of an interval in the chain whose lower endpoint is larger than `k`. The horns to fill are
inner horns, except for those of the chains which end with `[i, j]` and `[i, k]`.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

open Index

instance (n : SimplexCategory) : Finite (Index.{u} n) :=
  .of_injective (β := Fin (n.len + 1) × Fin (n.len + 1))
    (fun I ↦ ((OrderDual.ofDual I.down).fst, (OrderDual.ofDual I.down).snd)) fun _ _ h ↦
      Index.ext (congrArg (fun x ↦ (x.1 : ℕ)) h) (congrArg (fun x ↦ (x.2 : ℕ)) h)

section Max

variable {n : SimplexCategory}

open Classical in
/-- The largest value of `f` on the intervals in `T` which satisfy `q`, or `0` if there is no such
interval. -/
noncomputable def maxOn (q : Index.{u} n → Prop) (f : Index.{u} n → ℕ)
    (T : Set (Index.{u} n)) : ℕ :=
  ((Set.toFinite {I | I ∈ T ∧ q I}).toFinset).sup f

variable {q : Index.{u} n → Prop} {f : Index.{u} n → ℕ} {T U : Set (Index.{u} n)}

lemma le_maxOn {I : Index.{u} n} (hI : I ∈ T) (h : q I) : f I ≤ maxOn q f T :=
  Finset.le_sup (f := f) (by simpa using ⟨hI, h⟩)

lemma exists_eq_maxOn {I : Index.{u} n} (hI : I ∈ T) (h : q I) :
    ∃ J ∈ T, q J ∧ f J = maxOn q f T := by
  classical
  obtain ⟨J, hJ, he⟩ := Finset.exists_mem_eq_sup
    ((Set.toFinite {I | I ∈ T ∧ q I}).toFinset) ⟨I, by simpa using ⟨hI, h⟩⟩ f
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hJ
  exact ⟨J, hJ.1, hJ.2, he.symm⟩

lemma maxOn_le {a : ℕ} (h : ∀ I ∈ T, q I → f I ≤ a) : maxOn q f T ≤ a :=
  Finset.sup_le fun I hI ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI
    exact h I hI.1 hI.2

lemma maxOn_mono (h : T ⊆ U) : maxOn q f T ≤ maxOn q f U :=
  maxOn_le fun _ hI h' ↦ le_maxOn (h hI) h'

lemma maxOn_insert {J : Index.{u} n} (h : q J → f J ≤ maxOn q f T) :
    maxOn q f (insert J T) = maxOn q f T :=
  le_antisymm (maxOn_le (by
    rintro I (rfl | hI) h'
    exacts [h h', le_maxOn hI h'])) (maxOn_mono (Set.subset_insert _ _))

lemma maxOn_diff {J : Index.{u} n} (h : q J → f J < maxOn q f T) :
    maxOn q f (T \ {J}) = maxOn q f T := by
  refine le_antisymm (maxOn_mono Set.sdiff_subset) (maxOn_le fun I hI h' ↦ ?_)
  obtain ⟨K, hK, hK', he⟩ := exists_eq_maxOn (f := f) hI h'
  refine (le_maxOn hI h').trans (he ▸ le_maxOn ⟨hK, ?_⟩ hK')
  rintro rfl
  exact (h hK').ne he

end Max

section Toggle

variable {N : ℕ} (k : Fin (N + 3))

/-- The interval `[0, k]`. -/
abbrev lowerPart : Index.{u} ⦋N + 2⦌ := interval 0 k (Fin.zero_le _)

/-- The chains of intervals in `{0, …, N + 2}` which have every element other than `k` as an
endpoint, except those which consist of `[0, N + 2]` and `[0, k]`. -/
def IsInnerMissing (T : Set (Index.{u} ⦋N + 2⦌)) : Prop :=
  (∀ r : ℕ, r ≤ N + 2 → r ≠ k → ∃ I ∈ T, I.lo = r ∨ I.hi = r) ∧
    ∃ I ∈ T, I ≠ total N ∧ I ≠ lowerPart k

variable {k}

lemma IsInnerMissing.mono {T U : Set (Index.{u} ⦋N + 2⦌)} (h : IsInnerMissing k T) (hTU : T ⊆ U) :
    IsInnerMissing k U :=
  ⟨fun r hr hr' ↦ let ⟨I, hI, hI'⟩ := h.1 r hr hr'; ⟨I, hTU hI, hI'⟩,
    let ⟨I, hI, hI'⟩ := h.2; ⟨I, hTU hI, hI'⟩⟩

variable (k) in
/-- The subcomplex of the nerve of the poset of intervals in `{0, …, N + 2}` consisting of the
chains which omit an element other than `k` as an endpoint, and of the edge from `[0, N + 2]` to
`[0, k]`. -/
def innerHorn : (nerve (Index.{u} ⦋N + 2⦌)).Subcomplex where
  obj _ := {s | ¬ IsInnerMissing k (Set.range s.obj)}
  map θ s hs h := hs (h.mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))

variable (k) in
/-- The largest lower endpoint of an interval in `T` with upper endpoint larger than `k`. -/
noncomputable def maxLo (T : Set (Index.{u} ⦋N + 2⦌)) : ℕ := maxOn (fun I ↦ k < I.hi) lo T

variable (k) in
/-- The largest upper endpoint of an interval in `T` with lower endpoint larger than `k`. -/
noncomputable def maxHi (T : Set (Index.{u} ⦋N + 2⦌)) : ℕ := maxOn (fun I ↦ k < I.lo) hi T

lemma maxHi_lt (T : Set (Index.{u} ⦋N + 2⦌)) : maxHi k T < N + 3 :=
  Nat.lt_succ_of_le (maxOn_le fun I _ _ ↦ I.hi_le)

open Classical in
variable (k) in
/-- The element which is added to a missing chain or removed from it. -/
noncomputable def innerToggled (T : Set (Index.{u} ⦋N + 2⦌)) : Index.{u} ⦋N + 2⦌ :=
  if h : maxLo k T ≤ k then interval ⟨maxLo k T, h.trans_lt k.is_lt⟩ k h
  else interval k ⟨max (k : ℕ) (maxHi k T), max_lt k.is_lt (maxHi_lt T)⟩
    (Fin.le_def.2 (le_max_left _ _))

lemma lo_innerToggled_of_le {T : Set (Index.{u} ⦋N + 2⦌)} (h : maxLo k T ≤ k) :
    lo (innerToggled k T) = maxLo k T ∧ hi (innerToggled k T) = k := by
  rw [innerToggled, dite_eq_left h]
  exact ⟨rfl, rfl⟩

lemma lo_innerToggled_of_lt {T : Set (Index.{u} ⦋N + 2⦌)} (h : (k : ℕ) < maxLo k T) :
    lo (innerToggled k T) = k ∧ hi (innerToggled k T) = max (k : ℕ) (maxHi k T) := by
  rw [innerToggled, dite_eq_right h.not_ge]
  exact ⟨rfl, rfl⟩

lemma innerToggled_congr {T U : Set (Index.{u} ⦋N + 2⦌)} (h : maxLo k T = maxLo k U)
    (h' : maxHi k T = maxHi k U) : innerToggled k T = innerToggled k U := by
  unfold innerToggled
  simp only [h, h']

lemma maxLo_insert (T : Set (Index.{u} ⦋N + 2⦌)) :
    maxLo k (insert (innerToggled k T) T) = maxLo k T :=
  maxOn_insert fun h ↦ by
    change _ ≤ maxLo k T
    rcases le_or_gt (maxLo k T) k with h' | h'
    · have := lo_innerToggled_of_le h'
      omega
    · have := lo_innerToggled_of_lt h'
      omega

lemma maxHi_insert (T : Set (Index.{u} ⦋N + 2⦌)) :
    maxHi k (insert (innerToggled k T) T) = maxHi k T :=
  maxOn_insert fun h ↦ by
    rcases le_or_gt (maxLo k T) k with h' | h'
    · have := lo_innerToggled_of_le h'
      omega
    · have := lo_innerToggled_of_lt h'
      omega

lemma maxLo_diff (T : Set (Index.{u} ⦋N + 2⦌)) :
    maxLo k (T \ {innerToggled k T}) = maxLo k T :=
  maxOn_diff fun h ↦ by
    change _ < maxLo k T
    rcases le_or_gt (maxLo k T) k with h' | h'
    · have := lo_innerToggled_of_le h'
      omega
    · have := lo_innerToggled_of_lt h'
      omega

lemma maxHi_diff (T : Set (Index.{u} ⦋N + 2⦌)) :
    maxHi k (T \ {innerToggled k T}) = maxHi k T :=
  maxOn_diff fun h ↦ by
    rcases le_or_gt (maxLo k T) k with h' | h'
    · have := lo_innerToggled_of_le h'
      omega
    · have := lo_innerToggled_of_lt h'
      omega

/-- In a missing chain there is an interval whose lower endpoint is `maxLo`. -/
lemma IsInnerMissing.exists_maxLo {T : Set (Index.{u} ⦋N + 2⦌)} (h : IsInnerMissing k T)
    (hk : (k : ℕ) < N + 2) : ∃ I ∈ T, (k : ℕ) < I.hi ∧ I.lo = maxLo k T := by
  obtain ⟨I, hI, hI'⟩ := h.1 (N + 2) le_rfl hk.ne'
  have := I.hi_le
  have := I.lo_le_hi
  exact exists_eq_maxOn (f := lo) hI (by omega)

lemma exists_maxHi {T : Set (Index.{u} ⦋N + 2⦌)} (h : (k : ℕ) < maxLo k T) :
    ∃ I ∈ T, (k : ℕ) < I.lo ∧ I.hi = maxHi k T := by
  by_contra! H
  have : maxLo k T ≤ k := maxOn_le fun I hI _ ↦ by
    by_contra! hlt
    obtain ⟨J, hJ, h₁, h₂⟩ := exists_eq_maxOn (q := fun I ↦ (k : ℕ) < I.lo) (f := hi) hI hlt
    exact H J hJ h₁ h₂
  omega

lemma IsInnerMissing.comparable {T : Set (Index.{u} ⦋N + 2⦌)} (h : IsInnerMissing k T)
    (hk : (k : ℕ) < N + 2) (hT : IsChain (· < ·) T) {I : Index.{u} ⦋N + 2⦌} (hI : I ∈ T) :
    innerToggled k T ≤ I ∨ I ≤ innerToggled k T := by
  rcases le_or_gt (maxLo k T) k with h' | h'
  · obtain ⟨J, hJ, hJ₁, hJ₂⟩ := h.exists_maxLo hk
    have hc := le_or_le_of_mem hT hI hJ
    have h₁ (hlt : (k : ℕ) < I.hi) : I.lo ≤ maxLo k T := le_maxOn (f := lo) hI hlt
    simp only [le_iff, lo_innerToggled_of_le h'] at hc ⊢
    omega
  · obtain ⟨J, hJ, hJ₁, hJ₂⟩ := exists_maxHi h'
    have hc := le_or_le_of_mem hT hI hJ
    have hJ' := J.lo_le_hi
    have h₁ (hlt : (k : ℕ) < I.lo) : I.hi ≤ maxHi k T := le_maxOn (f := hi) hI hlt
    simp only [le_iff, lo_innerToggled_of_lt h'] at hc ⊢
    omega

/-- Removing the toggled element from a missing chain gives a missing chain. -/
lemma IsInnerMissing.diff {T : Set (Index.{u} ⦋N + 2⦌)} (h : IsInnerMissing k T)
    (hk₀ : 0 < (k : ℕ)) (hk : (k : ℕ) < N + 2) : IsInnerMissing k (T \ {innerToggled k T}) := by
  -- An interval in the chain which has the endpoint of the toggled element different from `k`.
  obtain ⟨J, hJ, hJ₁, hJ₂⟩ : ∃ J ∈ T, J ≠ innerToggled k T ∧
      (∀ r : ℕ, r ≠ k → (lo (innerToggled k T) = r ∨ hi (innerToggled k T) = r) →
        J.lo = r ∨ J.hi = r) ∧ (lo (innerToggled k T) ≠ 0 → J.lo ≠ 0) := by
    rcases le_or_gt (maxLo k T) k with h' | h'
    · obtain ⟨J, hJ, hJ₁, hJ₂⟩ := h.exists_maxLo hk
      obtain ⟨e₁, e₂⟩ := lo_innerToggled_of_le h'
      refine ⟨J, hJ, ?_, fun r hr hr' ↦ by omega, fun _ ↦ by omega⟩
      rintro rfl
      omega
    · obtain ⟨J, hJ, hJ₁, hJ₂⟩ := exists_maxHi h'
      have hJ' := J.lo_le_hi
      obtain ⟨e₁, e₂⟩ := lo_innerToggled_of_lt h'
      refine ⟨J, hJ, ?_, fun r hr hr' ↦ by omega, fun _ ↦ by omega⟩
      rintro rfl
      omega
  refine ⟨fun r hr hr' ↦ ?_, ?_⟩
  · obtain ⟨I, hI, hI'⟩ := h.1 r hr hr'
    by_cases e : I = innerToggled k T
    · exact ⟨J, ⟨hJ, hJ₁⟩, hJ₂.1 r hr' (e ▸ hI')⟩
    · exact ⟨I, ⟨hI, e⟩, hI'⟩
  · obtain ⟨I, hI, hI₁, hI₂⟩ := h.2
    by_cases e : I = innerToggled k T
    · have h0 : lo (innerToggled k T) ≠ 0 := by
        intro h0
        rcases le_or_gt (maxLo k T) k with h' | h'
        · exact hI₂ (Index.ext (e ▸ h0) (e ▸ (lo_innerToggled_of_le h').2))
        · have := lo_innerToggled_of_lt h'
          omega
      have := hJ₂.2 h0
      exact ⟨J, ⟨hJ, hJ₁⟩, fun e ↦ this (e ▸ rfl), fun e ↦ this (e ▸ rfl)⟩
    · exact ⟨I, ⟨hI, e⟩, hI₁, hI₂⟩

variable (k) in
/-- The chains of intervals which are not in `innerHorn k` are matched by adding or removing the
interval `[i, k]`, where `i` is the largest lower endpoint of an interval in the chain with upper
endpoint larger than `k`, or the interval `[k, j]` if `i` is larger than `k`, where `j` is the
largest upper endpoint of an interval in the chain with lower endpoint larger than `k`. -/
noncomputable def innerToggle (hk₀ : 0 < (k : ℕ)) (hk : (k : ℕ) < N + 2) :
    nerve.Toggle (innerHorn.{u} k) where
  Out := IsInnerMissing k
  notMem_iff _ := not_not
  t := innerToggled k
  isChain_insert {T} hT h := by
    refine hT.insert fun I hI hne ↦ ?_
    exact (h.comparable hk hT hI).imp (lt_of_le_of_ne · hne) (lt_of_le_of_ne · hne.symm)
  out_insert _ h := h.mono (Set.subset_insert _ _)
  t_insert _ _ := innerToggled_congr (maxLo_insert _) (maxHi_insert _)
  out_diff _ h _ := h.diff hk₀ hk
  t_diff _ _ _ := innerToggled_congr (maxLo_diff _) (maxHi_diff _)
  nonempty _ h := let ⟨I, hI, _⟩ := h.2; ⟨I, hI⟩
  rank T := if maxLo k T ≤ k then maxLo k T else N + 3 + maxHi k T
  rank_lt {T U} _ _ _ hT hU' hTU hne hcard := by
    have hfin : U.Finite := Set.toFinite U
    have hmem : innerToggled k U ∈ T := by
      by_contra hn
      refine hne (Set.eq_of_subset_of_ncard_le (fun I hI ↦ ⟨hTU hI, ?_⟩) ?_ hfin.sdiff)
      · rintro rfl
        exact hn hI
      · have := Set.ncard_sdiff_singleton_add_one hU' hfin
        omega
    rw [maxLo_diff, maxHi_diff]
    have h₁ : maxLo k T ≤ maxLo k U := maxOn_mono hTU
    have h₂ : maxHi k T ≤ maxHi k U := maxOn_mono hTU
    have h₃ : innerToggled k T ≠ innerToggled k U := fun e ↦ hT (e ▸ hmem)
    by_cases hU : maxLo k U ≤ k
    · rw [ite_eq_left hU, ite_eq_left (h₁.trans hU)]
      refine lt_of_le_of_ne h₁ fun e ↦ h₃ (Index.ext ?_ ?_) <;>
        have e₁ := lo_innerToggled_of_le hU <;> have e₂ := lo_innerToggled_of_le (h₁.trans hU) <;>
        omega
    · rw [ite_eq_right hU]
      by_cases hT' : maxLo k T ≤ k
      · rw [ite_eq_left hT']
        omega
      · rw [ite_eq_right hT']
        have : maxHi k T ≠ maxHi k U := fun e ↦ by
          have e₁ := lo_innerToggled_of_lt (not_le.1 hU)
          have e₂ := lo_innerToggled_of_lt (not_le.1 hT')
          exact h₃ (Index.ext (by omega) (by omega))
        omega

lemma interval_le_interval {n : SimplexCategory} {i j l : Fin (n.len + 1)} (h : i ≤ j)
    (h' : j ≤ l) : interval.{u} i l (h.trans h') ≤ interval i j h :=
  ⟨le_rfl, h'⟩

/-- **Lifting along the inner horn of intervals.** Let `p` be an inner fibration and
`0 < k < N + 2`. A diagram on the chains of intervals in `{0, …, N + 2}` which omit an endpoint
other than `k`, and on the edge from `[0, N + 2]` to `[0, k]`, lifts to all intervals if the edges
from `[i, j]` to `[i, k]` with `i ≤ k < j` are sent to Cartesian edges whenever they are in the
domain. -/
theorem exists_lift_innerHorn {C S : SSet.{u}} (p : C ⟶ S) [InnerFibration p]
    (hk₀ : 0 < (k : ℕ)) (hk : (k : ℕ) < N + 2)
    (a : (innerHorn.{u} k : SSet) ⟶ C) (b : nerve (Index.{u} ⦋N + 2⦌) ⟶ S)
    (hab : a ≫ p = (innerHorn k).ι ≫ b)
    (h₁ : ∀ (i j : Fin (N + 3)) (hi : i ≤ k) (hj : k < j)
      (h : nerve.edgeLE (interval_le_interval.{u} (n := ⦋N + 2⦌) hi hj.le) ∈ (innerHorn k).obj _),
      (Edge.mk' (a.app _ ⟨_, h⟩)).IsCartesian p) :
    ∃ l : nerve (Index.{u} ⦋N + 2⦌) ⟶ C, (innerHorn k).ι ≫ l = a ∧ l ≫ p = b := by
  refine (innerToggle k hk₀ hk).exists_lift p a b hab (fun s hs ↦ ?_) fun s hs ↦ ?_
  · -- No chain starts with its toggled element.
    exfalso
    have ht : s.simplex.obj 0 = innerToggled k (Set.range s.simplex.obj) := hs ▸ s.obj_index
    rcases le_or_gt (maxLo k (Set.range s.simplex.obj)) k with h' | h'
    · obtain ⟨_, ⟨i, rfl⟩, hi₁, -⟩ := IsInnerMissing.exists_maxLo s.out hk
      have := le_iff.1 (s.simplex.monotone (Fin.zero_le i))
      have := lo_innerToggled_of_le h'
      rw [← ht] at this
      omega
    · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := s.out.1 0 (by omega) (by omega)
      have := le_iff.1 (s.simplex.monotone (Fin.zero_le i))
      have := (s.simplex.obj i).lo_le_hi
      have := lo_innerToggled_of_lt h'
      rw [← ht] at this
      omega
  · -- The chain ends with `[i, j]` and `[i, k]`.
    have ht : s.simplex.obj (Fin.last (s.dim + 1)) = innerToggled k (Set.range s.simplex.obj) :=
      hs ▸ s.obj_index
    rcases le_or_gt (maxLo k (Set.range s.simplex.obj)) k with h' | h'
    swap
    · exfalso
      obtain ⟨_, ⟨i, rfl⟩, hi₁, -⟩ := exists_maxHi h'
      have := le_iff.1 (show s.simplex.obj i ≤ s.simplex.obj (Fin.last (s.dim + 1)) from
        s.simplex.monotone (Fin.le_last i))
      have := lo_innerToggled_of_lt h'
      rw [← ht] at this
      omega
    obtain ⟨_, ⟨i, rfl⟩, hi₁, hi₂⟩ := IsInnerMissing.exists_maxLo s.out hk
    have e₀ := lo_innerToggled_of_le h'
    rw [← ht] at e₀
    have hil : i ≤ (Fin.last s.dim).castSucc := Fin.le_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 (by
      intro h0
      have h0' : i = Fin.last (s.dim + 1) := h0
      rw [h0'] at hi₁
      omega))
    have hm := le_iff.1 (s.simplex.monotone hil)
    have hm' := le_iff.1 (show s.simplex.obj (Fin.last s.dim).castSucc ≤
      s.simplex.obj (Fin.last (s.dim + 1)) from s.simplex.monotone (Fin.le_last _))
    have hne : s.simplex.obj (Fin.last s.dim).castSucc ≠ s.simplex.obj (Fin.last (s.dim + 1)) :=
      s.strictMono.injective.ne (Fin.castSucc_lt_last _).ne
    have h5 : hi (s.simplex.obj (Fin.last s.dim).castSucc) ≠ k := fun h ↦
      hne (Index.ext (by omega) (by omega))
    have hle := hi_le (s.simplex.obj (Fin.last s.dim).castSucc)
    change _ ≤ N + 2 at hle
    have key {x y : Index.{u} ⦋N + 2⦌} (h : x ≤ y) (i j : Fin (N + 3)) (hi : i ≤ k) (hj : k < j)
        (hx : x = interval (n := ⦋N + 2⦌) i j (hi.trans hj.le))
        (hy : y = interval (n := ⦋N + 2⦌) i k hi) :
        ∃ h' : nerve.edgeLE h ∈ (innerHorn k).obj _,
          (Edge.mk' (a.app _ ⟨_, h'⟩)).IsCartesian p := by
      subst hx hy
      have hm : nerve.edgeLE h ∈ (innerHorn k).obj _ := by
        rintro ⟨H, _, ⟨l, rfl⟩, H'⟩
        have h0 : (i : ℕ) = 0 := by
          obtain ⟨_, ⟨l, rfl⟩, h⟩ := H 0 (by omega) (by omega)
          fin_cases l
          · change (i : ℕ) = 0 ∨ (j : ℕ) = 0 at h
            omega
          · change (i : ℕ) = 0 ∨ (k : ℕ) = 0 at h
            omega
        have h1 : (j : ℕ) = N + 2 := by
          obtain ⟨_, ⟨l, rfl⟩, h⟩ := H (N + 2) (by omega) (by omega)
          fin_cases l
          · change (i : ℕ) = N + 2 ∨ (j : ℕ) = N + 2 at h
            omega
          · change (i : ℕ) = N + 2 ∨ (k : ℕ) = N + 2 at h
            omega
        fin_cases l
        · exact H'.1 (Index.ext h0 h1)
        · exact H'.2 (Index.ext h0 rfl)
      exact ⟨hm, h₁ i j hi hj hm⟩
    exact key _ ⟨lo (s.simplex.obj (Fin.last s.dim).castSucc), by omega⟩
      ⟨hi (s.simplex.obj (Fin.last s.dim).castSucc), by omega⟩
      (Fin.mk_le_of_le_val (by omega)) (Fin.lt_def.2 (show (k : ℕ) < hi _ by omega))
      (Index.ext rfl rfl) (Index.ext (by simp; omega) (by simp; omega))

end Toggle

end SSet.corr
