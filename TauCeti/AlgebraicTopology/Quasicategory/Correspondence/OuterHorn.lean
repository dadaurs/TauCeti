/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Interval
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Toggle

/-!
# Outer horns of interval diagrams

Let `n ≥ 2`. A map from the horn `Λ[n, 0]` to the simplicial set of correspondences in `C` is a
diagram in `C` on the chains of intervals in `{0, …, n}` whose endpoints omit an element of
`{1, …, n}`. If `C ⟶ S` is an inner fibration, such a diagram extends to all chains of intervals,
over a given diagram in `S`, provided that the edge from `[0, 1]` to `[0, 0]` is sent to a Cartesian
edge and the edge from `[0, n]` to `[1, n]` is defined and sent to a coCartesian edge
(`SSet.corr.exists_lift_outerHorn`).

For the proof, the missing chains are matched in pairs (`SSet.corr.toggle`): if `[1, u]` is the
largest interval in the chain with lower endpoint `1`, add or remove `[0, u]`; if there is no such
interval, the chain is `[0, n], …, [0, 1]`, possibly together with `[0, 0]`, and we add or remove
`[0, 0]`. The horns to fill are inner horns, except for those of the chains starting with `[0, n]`
and `[1, n]`, and of the chain ending with `[0, 1]` and `[0, 0]`.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

namespace Index

variable {n : SimplexCategory}

/-- The lower endpoint of an interval. -/
def lo (I : Index.{u} n) : ℕ := (OrderDual.ofDual I.down).fst

/-- The upper endpoint of an interval. -/
def hi (I : Index.{u} n) : ℕ := (OrderDual.ofDual I.down).snd

lemma lo_le_hi (I : Index.{u} n) : I.lo ≤ I.hi := (OrderDual.ofDual I.down).fst_le_snd

lemma hi_le (I : Index.{u} n) : I.hi ≤ n.len := Fin.is_le _

lemma le_iff {I J : Index.{u} n} : I ≤ J ↔ I.lo ≤ J.lo ∧ J.hi ≤ I.hi := Iff.rfl

@[simp]
lemma lo_interval (i j : Fin (n.len + 1)) (h : i ≤ j) : lo (interval.{u} i j h) = i := rfl

@[simp]
lemma hi_interval (i j : Fin (n.len + 1)) (h : i ≤ j) : hi (interval.{u} i j h) = j := rfl

lemma ext {I J : Index.{u} n} (h : I.lo = J.lo) (h' : I.hi = J.hi) : I = J :=
  le_antisymm (le_iff.2 ⟨h.le, h'.ge⟩) (le_iff.2 ⟨h.ge, h'.le⟩)

lemma le_or_le_of_mem {T : Set (Index.{u} n)} (hT : IsChain (· < ·) T) {I J : Index.{u} n}
    (hI : I ∈ T) (hJ : J ∈ T) : I ≤ J ∨ J ≤ I := by
  rcases eq_or_ne I J with rfl | hne
  · exact .inl le_rfl
  · exact (hT hI hJ hne).imp le_of_lt le_of_lt

end Index

section Toggle

open Index

variable (N : ℕ)

/-- The chains of intervals in `{0, …, N + 2}` which have every element of `{1, …, N + 2}` as an
endpoint, except the chain consisting of `[0, N + 2]` and `[1, N + 2]`. -/
def IsMissing (T : Set (Index.{u} ⦋N + 2⦌)) : Prop :=
  (∀ k, 1 ≤ k → k ≤ N + 2 → ∃ I ∈ T, I.lo = k ∨ I.hi = k) ∧
    ∃ I ∈ T, 1 < I.lo ∨ I.hi < N + 2

variable {N}

lemma IsMissing.mono {T U : Set (Index.{u} ⦋N + 2⦌)} (h : IsMissing N T) (hTU : T ⊆ U) :
    IsMissing N U :=
  ⟨fun k hk hk' ↦ let ⟨I, hI, hI'⟩ := h.1 k hk hk'; ⟨I, hTU hI, hI'⟩,
    let ⟨I, hI, hI'⟩ := h.2; ⟨I, hTU hI, hI'⟩⟩

variable (N) in
/-- The subcomplex of the nerve of the poset of intervals in `{0, …, N + 2}` consisting of the
chains which omit an element of `{1, …, N + 2}` as an endpoint, and of the edge from `[0, N + 2]` to
`[1, N + 2]`. -/
def outerHorn : (nerve (Index.{u} ⦋N + 2⦌)).Subcomplex where
  obj _ := {s | ¬ IsMissing N (Set.range s.obj)}
  map θ s hs h := hs (h.mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))

open Classical in
/-- The largest upper endpoint of an interval in `T` with lower endpoint `1`, or `0` if there is no
such interval. -/
noncomputable def topOne (T : Set (Index.{u} ⦋N + 2⦌)) : ℕ :=
  ((Finset.range (N + 3)).filter fun u ↦
    ∃ I : Index.{u} ⦋N + 2⦌, I ∈ T ∧ I.lo = 1 ∧ I.hi = u).sup id

lemma topOne_lt (T : Set (Index.{u} ⦋N + 2⦌)) : topOne T < N + 3 := by
  classical
  exact Nat.lt_succ_of_le (Finset.sup_le fun u hu ↦ by
    have := Finset.mem_range.1 (Finset.mem_filter.1 hu).1
    exact Nat.le_of_lt_succ this)

lemma hi_le_topOne {T : Set (Index.{u} ⦋N + 2⦌)} {I : Index.{u} ⦋N + 2⦌} (hI : I ∈ T)
    (h : I.lo = 1) : I.hi ≤ topOne T := by
  classical
  exact Finset.le_sup (f := id) (Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le I.hi_le), I, hI, h, rfl⟩)

lemma exists_hi_eq_topOne {T : Set (Index.{u} ⦋N + 2⦌)} (h : topOne T ≠ 0) :
    ∃ I ∈ T, I.lo = 1 ∧ I.hi = topOne T := by
  classical
  have hne : ((Finset.range (N + 3)).filter fun u ↦
      ∃ I : Index.{u} ⦋N + 2⦌, I ∈ T ∧ I.lo = 1 ∧ I.hi = u).Nonempty := by
    by_contra h'
    exact h (by rw [topOne, Finset.not_nonempty_iff_eq_empty.1 h']; rfl)
  obtain ⟨u, hu, he⟩ := Finset.exists_mem_eq_sup _ hne id
  have : topOne T = u := he
  rw [this]
  exact (Finset.mem_filter.1 hu).2

lemma topOne_mono {T U : Set (Index.{u} ⦋N + 2⦌)} (h : T ⊆ U) : topOne T ≤ topOne U := by
  by_cases h0 : topOne T = 0
  · exact h0 ▸ Nat.zero_le _
  · obtain ⟨I, hI, h₁, h₂⟩ := exists_hi_eq_topOne h0
    exact h₂ ▸ hi_le_topOne (h hI) h₁

/-- The interval `[0, u]`, where `[1, u]` is the largest interval in `T` with lower endpoint `1`. -/
noncomputable def toggled (T : Set (Index.{u} ⦋N + 2⦌)) : Index.{u} ⦋N + 2⦌ :=
  interval 0 ⟨topOne T, topOne_lt T⟩ (Fin.zero_le _)

@[simp]
lemma lo_toggled (T : Set (Index.{u} ⦋N + 2⦌)) : lo (toggled T) = 0 := rfl

@[simp]
lemma hi_toggled (T : Set (Index.{u} ⦋N + 2⦌)) : hi (toggled T) = topOne T := rfl

lemma toggled_congr {T U : Set (Index.{u} ⦋N + 2⦌)} (h : topOne T = topOne U) :
    toggled T = toggled U :=
  Index.ext rfl h

lemma topOne_eq {T U : Set (Index.{u} ⦋N + 2⦌)} (h : ∀ I, I.lo = 1 → (I ∈ T ↔ I ∈ U)) :
    topOne T = topOne U := by
  unfold topOne
  congr! 4 with u _ I
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(h I h₂.1).1 h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨(h I h₂.1).2 h₁, h₂⟩⟩

lemma ne_toggled (T : Set (Index.{u} ⦋N + 2⦌)) {I : Index.{u} ⦋N + 2⦌} (hI : I.lo = 1) :
    I ≠ toggled T := by
  rintro rfl
  simp at hI

lemma topOne_insert (T : Set (Index.{u} ⦋N + 2⦌)) :
    topOne (insert (toggled T) T) = topOne T :=
  topOne_eq fun I hI ↦ by simp [ne_toggled T hI]

lemma topOne_diff (T : Set (Index.{u} ⦋N + 2⦌)) :
    topOne (T \ {toggled T}) = topOne T :=
  topOne_eq fun I hI ↦ by simp [ne_toggled T hI]

/-- A chain without intervals with lower endpoint `1` only contains intervals with lower endpoint
`0`. -/
lemma IsMissing.lo_eq_zero {T : Set (Index.{u} ⦋N + 2⦌)} (h : IsMissing N T)
    (hT : IsChain (· < ·) T) (h0 : topOne T = 0) {I : Index.{u} ⦋N + 2⦌} (hI : I ∈ T) :
    I.lo = 0 := by
  have h1 (J) (hJ : J ∈ T) : J.lo ≠ 1 := fun e ↦ by
    have := hi_le_topOne hJ e
    have h' := J.lo_le_hi
    omega
  obtain ⟨J, hJ, h'⟩ := h.1 1 le_rfl (by omega)
  have hJ₁ := h1 J hJ
  have hI₁ := h1 I hI
  have hJ' := J.lo_le_hi
  have hI' := I.lo_le_hi
  have := le_or_le_of_mem hT hI hJ
  simp only [le_iff] at this
  omega

lemma IsMissing.comparable {T : Set (Index.{u} ⦋N + 2⦌)} (h : IsMissing N T)
    (hT : IsChain (· < ·) T) {I : Index.{u} ⦋N + 2⦌} (hI : I ∈ T) :
    toggled T ≤ I ∨ I ≤ toggled T := by
  by_cases h0 : topOne T = 0
  · right
    exact le_iff.2 ⟨(h.lo_eq_zero hT h0 hI).le, by simp [h0]⟩
  · obtain ⟨J, hJ, h₁, h₂⟩ := exists_hi_eq_topOne h0
    have hc := le_or_le_of_mem hT hI hJ
    have hI₁ := hi_le_topOne hI
    simp only [le_iff, lo_toggled, hi_toggled] at hc ⊢
    omega

variable (N) in
/-- The chains of intervals which are not in `outerHorn N` are matched by adding or removing the
interval `[0, u]`, where `[1, u]` is the largest interval in the chain with lower endpoint `1`, or
the interval `[0, 0]` if there is no such interval. -/
noncomputable def toggle : nerve.Toggle (outerHorn.{u} N) where
  Out := IsMissing N
  notMem_iff _ := not_not
  t := toggled
  isChain_insert {T} hT h := by
    refine hT.insert fun I hI hne ↦ ?_
    exact (h.comparable hT hI).imp (lt_of_le_of_ne · hne) (lt_of_le_of_ne · hne.symm)
  out_insert _ h := h.mono (Set.subset_insert _ _)
  t_insert _ _ := toggled_congr (topOne_insert _)
  out_diff {T} hT h _ := by
    by_cases h0 : topOne T = 0
    · have H (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ N + 2) : ∃ I ∈ T \ {toggled T}, I.hi = k := by
        obtain ⟨I, hI, hI'⟩ := h.1 k hk hk'
        have hI₀ := h.lo_eq_zero hT h0 hI
        have hI'' : I.hi = k := by omega
        refine ⟨I, ⟨hI, fun e ↦ ?_⟩, hI''⟩
        have := congrArg hi (show I = toggled T from e)
        simp only [hi_toggled] at this
        omega
      refine ⟨fun k hk hk' ↦ let ⟨I, hI, hI'⟩ := H k hk hk'; ⟨I, hI, .inr hI'⟩, ?_⟩
      obtain ⟨I, hI, hI'⟩ := H 1 le_rfl (by omega)
      exact ⟨I, hI, .inr (by omega)⟩
    · obtain ⟨J, hJ, h₁, h₂⟩ := exists_hi_eq_topOne h0
      have hJ' : J ∈ T \ {toggled T} := ⟨hJ, ne_toggled T h₁⟩
      refine ⟨fun k hk hk' ↦ ?_, ?_⟩
      · obtain ⟨I, hI, hI'⟩ := h.1 k hk hk'
        by_cases hIt : I = toggled T
        · subst hIt
          simp only [lo_toggled, hi_toggled] at hI'
          exact ⟨J, hJ', .inr (by omega)⟩
        · exact ⟨I, ⟨hI, hIt⟩, hI'⟩
      · obtain ⟨I, hI, hI'⟩ := h.2
        by_cases hIt : I = toggled T
        · subst hIt
          simp only [lo_toggled, hi_toggled] at hI'
          exact ⟨J, hJ', .inr (by omega)⟩
        · exact ⟨I, ⟨hI, hIt⟩, hI'⟩
  t_diff _ _ _ := toggled_congr (topOne_diff _)
  nonempty _ h := let ⟨I, hI, _⟩ := h.2; ⟨I, hI⟩
  rank := topOne
  rank_lt {T U} _ _ _ hT hU' hTU hne hcard := by
    have hfin : U.Finite := Set.finite_of_ncard_ne_zero (by omega)
    have hmem : toggled U ∈ T := by
      by_contra hn
      refine hne (Set.eq_of_subset_of_ncard_le (fun I hI ↦ ⟨hTU hI, ?_⟩) ?_ hfin.sdiff)
      · rintro rfl
        exact hn hI
      · have := Set.ncard_sdiff_singleton_add_one hU' hfin
        omega
    rw [topOne_diff]
    exact lt_of_le_of_ne (topOne_mono hTU) fun e ↦ hT (toggled_congr e ▸ hmem)

/-- The interval `[0, N + 2]`. -/
abbrev total (N : ℕ) : Index.{u} ⦋N + 2⦌ := interval 0 (Fin.last _) (Fin.zero_le _)

/-- The interval `[1, N + 2]`. -/
abbrev upperPart (N : ℕ) : Index.{u} ⦋N + 2⦌ := interval 1 (Fin.last _) (Fin.le_last _)

/-- The interval `[0, 1]`. -/
abbrev firstPart (N : ℕ) : Index.{u} ⦋N + 2⦌ := interval 0 1 (Fin.zero_le _)

/-- The interval `[0, 0]`. -/
abbrev bottom (N : ℕ) : Index.{u} ⦋N + 2⦌ := interval 0 0 le_rfl

lemma total_le_upperPart : total.{u} N ≤ upperPart N := ⟨Fin.zero_le _, le_rfl⟩

lemma firstPart_le_bottom : firstPart.{u} N ≤ bottom N := ⟨le_rfl, Fin.zero_le _⟩

lemma firstEdge_mem : nerve.edgeLE (total_le_upperPart.{u} (N := N)) ∈ (outerHorn N).obj _ := by
  rintro ⟨-, _, ⟨i, rfl⟩, h⟩
  fin_cases i
  · change 1 < lo (total N) ∨ hi (total N) < N + 2 at h
    simp at h
  · change 1 < lo (upperPart N) ∨ hi (upperPart N) < N + 2 at h
    simp at h

lemma lastEdge_mem : nerve.edgeLE (firstPart_le_bottom.{u} (N := N)) ∈ (outerHorn N).obj _ := by
  rintro ⟨h, -⟩
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := h 2 (by omega) (by omega)
  fin_cases i
  · change lo (firstPart N) = 2 ∨ hi (firstPart N) = 2 at h
    simp at h
  · change lo (bottom N) = 2 ∨ hi (bottom N) = 2 at h
    simp at h

/-- **Lifting along the outer horn of intervals.** Let `p` be an inner fibration. A diagram on the
chains of intervals in `{0, …, N + 2}` which omit one of the endpoints `1, …, N + 2`, and on the
edge from `[0, N + 2]` to `[1, N + 2]`, lifts to all intervals if this edge is sent to a coCartesian
edge and the edge from `[0, 1]` to `[0, 0]` to a Cartesian edge. -/
theorem exists_lift_outerHorn {C S : SSet.{u}} (p : C ⟶ S) [InnerFibration p]
    (a : (outerHorn.{u} N : SSet) ⟶ C) (b : nerve (Index.{u} ⦋N + 2⦌) ⟶ S)
    (hab : a ≫ p = (outerHorn N).ι ≫ b)
    (h₀ : (Edge.mk' (a.app _ ⟨_, firstEdge_mem⟩)).IsCoCartesian p)
    (h₁ : (Edge.mk' (a.app _ ⟨_, lastEdge_mem⟩)).IsCartesian p) :
    ∃ l : nerve (Index.{u} ⦋N + 2⦌) ⟶ C, (outerHorn N).ι ≫ l = a ∧ l ≫ p = b := by
  refine (toggle N).exists_lift p a b hab (fun s hs ↦ ?_) fun s hs ↦ ?_
  · -- The chain starts with `[0, N + 2]` and `[1, N + 2]`.
    have ht : s.simplex.obj 0 = toggled (Set.range s.simplex.obj) := hs ▸ s.obj_index
    obtain ⟨_, ⟨i, rfl⟩, hiN⟩ := s.out.1 (N + 2) (by omega) le_rfl
    have hi' := le_iff.1 (s.simplex.monotone (Fin.zero_le i))
    have hle := (s.simplex.obj i).lo_le_hi
    have hlt := topOne_lt (Set.range s.simplex.obj)
    have hle' := hi_le (s.simplex.obj i)
    change _ ≤ N + 2 at hle'
    rw [ht] at hi'
    simp only [lo_toggled, hi_toggled] at hi'
    have h2 : topOne (Set.range s.simplex.obj) = N + 2 := by omega
    obtain ⟨_, ⟨j, rfl⟩, hj₁, hj₂⟩ := exists_hi_eq_topOne
      (show topOne (Set.range s.simplex.obj) ≠ 0 by omega)
    have hj : (1 : Fin (s.dim + 2)) ≤ j := Fin.one_le_of_ne_zero (by
      intro h0
      rw [h0, ht, lo_toggled] at hj₁
      omega)
    have e₀ : s.simplex.obj 0 = total N := ht.trans (Index.ext rfl h2)
    have e₁ : s.simplex.obj 1 = upperPart N := by
      have hm := le_iff.1 (s.simplex.monotone hj)
      have hm' := le_iff.1 (s.simplex.monotone (Fin.zero_le 1))
      have hne : s.simplex.obj 0 ≠ s.simplex.obj 1 := s.strictMono.injective.ne (by simp)
      have h3 : hi (s.simplex.obj 0) = N + 2 := by rw [e₀]; rfl
      have h4 : lo (s.simplex.obj 0) = 0 := by rw [e₀]; rfl
      have h5 : lo (s.simplex.obj 1) ≠ 0 := fun h ↦ hne (Index.ext (h4.trans h.symm) (by omega))
      refine Index.ext ?_ ?_
      · change _ = 1
        omega
      · change _ = N + 2
        omega
    have key {x y : Index.{u} ⦋N + 2⦌} (hx : x = total N) (hy : y = upperPart N) (h : x ≤ y) :
        ∃ h' : nerve.edgeLE h ∈ (outerHorn N).obj _,
          (Edge.mk' (a.app _ ⟨_, h'⟩)).IsCoCartesian p := by
      subst hx hy
      exact ⟨firstEdge_mem, h₀⟩
    exact key e₀ e₁ _
  · -- The chain ends with `[0, 1]` and `[0, 0]`.
    have ht : s.simplex.obj (Fin.last (s.dim + 1)) = toggled (Set.range s.simplex.obj) :=
      hs ▸ s.obj_index
    have h2 : topOne (Set.range s.simplex.obj) = 0 := by
      by_contra h2
      obtain ⟨_, ⟨j, rfl⟩, hj₁, -⟩ := exists_hi_eq_topOne h2
      have := (le_iff.1 (s.simplex.monotone (Fin.le_last j))).1
      rw [ht, lo_toggled] at this
      omega
    have e₀ : s.simplex.obj (Fin.last (s.dim + 1)) = bottom N := ht.trans (Index.ext rfl h2)
    have h3 : lo (s.simplex.obj (Fin.last (s.dim + 1))) = 0 := by rw [e₀]; rfl
    have h4 : hi (s.simplex.obj (Fin.last (s.dim + 1))) = 0 := by rw [e₀]; rfl
    obtain ⟨_, ⟨i, rfl⟩, hi'⟩ := s.out.1 1 le_rfl (by omega)
    have hi₀ : lo (s.simplex.obj i) ≤ lo (s.simplex.obj (Fin.last (s.dim + 1))) :=
      (le_iff.1 (s.simplex.monotone (Fin.le_last i))).1
    have hi₁ : i ≤ (Fin.last s.dim).castSucc := Fin.le_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 (by
      intro h0
      have h0' : i = Fin.last (s.dim + 1) := h0
      rw [h0'] at hi'
      omega))
    have e₁ : s.simplex.obj (Fin.last s.dim).castSucc = firstPart N := by
      have hm := le_iff.1 (s.simplex.monotone hi₁)
      have hm' := le_iff.1 (s.simplex.monotone (Fin.le_last (Fin.last s.dim).castSucc))
      have hne : s.simplex.obj (Fin.last s.dim).castSucc ≠ s.simplex.obj (Fin.last (s.dim + 1)) :=
        s.strictMono.injective.ne (Fin.castSucc_lt_last _).ne
      have h5 : hi (s.simplex.obj (Fin.last s.dim).castSucc) ≠ 0 := fun h ↦
        hne (Index.ext (by omega) (h.trans h4.symm))
      refine Index.ext ?_ ?_
      · change _ = 0
        omega
      · change _ = 1
        omega
    have key {x y : Index.{u} ⦋N + 2⦌} (hx : x = firstPart N) (hy : y = bottom N) (h : x ≤ y) :
        ∃ h' : nerve.edgeLE h ∈ (outerHorn N).obj _,
          (Edge.mk' (a.app _ ⟨_, h'⟩)).IsCartesian p := by
      subst hx hy
      exact ⟨lastEdge_mem, h₁⟩
    exact key e₁ e₀ _

end Toggle

end SSet.corr
