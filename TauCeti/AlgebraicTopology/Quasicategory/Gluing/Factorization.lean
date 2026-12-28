/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Triangle
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.InsertionPullback
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.SquareComparison
import Mathlib.Data.Set.Card

/-!
# Factoring a triangular grid

Let `(C, E₀)` and `(C, E)` be geometric setups on a quasicategory with `E ⊆ E₀`, and let `E'` be a
class of edges such that every edge in `E₀` is an edge of `E'` followed by an edge of `E`. Let `L`
be a triangular grid in `E₀`, indexed by the pairs `i ≤ j` in `{0, …, n}`, whose maps in the first
coordinate lie in `E`. Then `L` receives a map from a triangular grid with the same diagonal whose
maps in the first coordinate lie in `E` and whose elementary maps in the second coordinate lie in
`E'`, and this map is constant on the diagonal
(`SSet.IsGeometricSetup.exists_factorization_triangle`).

The new grid is built by adding the pairs `(i, j)` in the order of the length `j - i`. Its value at
`(i, j)` is obtained by factoring the map from the value at `(i, j - 1)` to the pullback of the
value at `(i + 1, j)` and `L (i, j)` over `L (i + 1, j)`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 4.
-/

public section

universe u

open CategoryTheory Simplicial Opposite CategoryTheory.nerve TauCeti TauCeti.Triangle
  MonoidalCategory CartesianMonoidalCategory

namespace SSet.IsGeometricSetup

variable {C : SSet.{u}} {E₀ E E' : Set (C _⦋1⦌)} {n : ℕ}

/-- The part of the prism on which the factorization is prescribed. -/
private def base (n : ℕ) : Set (Prism.{u} n) := {z | z.level = 1 ∨ z.1.row = z.1.col}

/-- A partially defined factorization, on a subset of the prism. -/
private structure Partial (E E' : Set (C _⦋1⦌)) (F₀ : nerve (Prism.{u} n) ⟶ C)
    (S : Set (Prism.{u} n)) (F : nerve S ⟶ C) : Prop where
  restrict (h : base n ⊆ S) :
    setMap h ≫ F = nerveMap (Subtype.val_monotone (· ∈ base n)).functor ≫ F₀
  vert (x y : S) (h : x ≤ y) (hx : x.val.level = 0) (hy : y.val.level = 0)
    (hc : x.val.1.col = y.val.1.col) : F.app _ (leEdge h).edge ∈ E
  cross (x y : S) (h : x ≤ y) (hx : x.val.level = 0) (hy : y.val.level = 1)
    (hr : x.val.1.row = y.val.1.row) (hc : x.val.1.col = y.val.1.col) :
    F.app _ (leEdge h).edge ∈ E
  hor (x y : S) (h : x ≤ y) (hx : x.val.level = 0) (hy : y.val.level = 0)
    (hr : x.val.1.row = y.val.1.row) (hc : y.val.1.col = x.val.1.col + 1) :
    F.app _ (leEdge h).edge ∈ E'

/-- The inclusion of a subset of a poset sends edges to edges. -/
private lemma nerveMap_val_app_leEdge {P : Type u} [PartialOrder P] {S : Set P} {x y : S}
    (h : x ≤ y) : (nerveMap (Subtype.val_monotone (· ∈ S)).functor).app _ (leEdge h).edge =
      (leEdge (show x.val ≤ y.val from h)).edge :=
  edge_eq_of_eq ((leEdge h).map (nerveMap (Subtype.val_monotone (· ∈ S)).functor)) _ rfl rfl

/-- On the base, a partial factorization is the given diagram. -/
private lemma Partial.app_leEdge {F₀ : nerve (Prism.{u} n) ⟶ C} {S : Set (Prism.{u} n)}
    {F : nerve S ⟶ C} (hF : Partial E E' F₀ S F) (hS : base n ⊆ S) {x y : Prism.{u} n}
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x ∈ base n) (hy' : y ∈ base n) (h : x ≤ y) :
    F.app _ (leEdge (show (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ from h)).edge = F₀.app _ (leEdge h).edge := by
  have h₁ := congrArg (fun G ↦ G.app _
    (leEdge (show (⟨x, hx'⟩ : base n) ≤ ⟨y, hy'⟩ from h)).edge) (hF.restrict hS)
  refine Eq.trans ?_ (h₁.trans ?_)
  · exact congrArg _ (setMap_app_leEdge (x := ⟨x, hx'⟩) (y := ⟨y, hy'⟩) hS h).symm
  · exact congrArg (F₀.app _) (nerveMap_val_app_leEdge (x := ⟨x, hx'⟩) (y := ⟨y, hy'⟩) h)

/-- A map from the lower to the upper level lies in `E₀` if the given diagram has maps in `E₀`. -/
private lemma Partial.app_leEdge_mem {F₀ : nerve (Prism.{u} n) ⟶ C} {S : Set (Prism.{u} n)}
    {F : nerve S ⟶ C} (hF : Partial E E' F₀ S F) (hE₀ : IsGeometricSetup C E₀) (hE₀' : E ⊆ E₀)
    (hS : base n ⊆ S) (hF₀ : ∀ (x y : Prism.{u} n) (h : x ≤ y), F₀.app _ (leEdge h).edge ∈ E₀)
    {x y : Prism.{u} n} (hx : x ∈ S) (hy : y ∈ S) (hx₀ : x.level = 0) (hy₁ : y.level = 1)
    (h : x ≤ y) : F.app _ (leEdge (show (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ from h)).edge ∈ E₀ := by
  have h₁ : Prism.top x.1 ≤ y := Prism.le_iff.2 (by
    have := Prism.le_iff.1 h
    simp only [Prism.top_fst, Prism.level_top]
    lia)
  have h₂ : x ≤ Prism.top x.1 := Prism.le_iff.2 (by simp [hx₀])
  refine hE₀.app_leEdge_mem_of_le F (x := ⟨x, hx⟩) (y := ⟨Prism.top x.1, hS (.inl rfl)⟩)
    (z := ⟨y, hy⟩) h₂ h₁ (hE₀' (hF.cross ⟨x, _⟩ ⟨_, _⟩ h₂ hx₀ rfl rfl rfl)) ?_
  exact (hF.app_leEdge hS (hS (.inl rfl)) hy (.inl rfl) (.inl hy₁) h₁).symm ▸ hF₀ _ _ h₁

variable [Quasicategory C] (hE : IsGeometricSetup C E)
include hE

private lemma exists_partial
    (hE₀ : IsGeometricSetup C E₀) (hE₀' : E ⊆ E₀)
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E₀ → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E' ∧ p.edge ∈ E)
    (F₀ : nerve (Prism.{u} n) ⟶ C)
    (hF₀₀ : ∀ (x y : Prism.{u} n) (h : x ≤ y), F₀.app _ (leEdge h).edge ∈ E₀)
    (hF₀ : ∀ (x y : Prism.{u} n) (h : x ≤ y), x.level = 1 → y.level = 1 → x.1.col = y.1.col →
      F₀.app _ (leEdge h).edge ∈ E)
    (hF₀' : ∀ (x y : Prism.{u} n) (h : x ≤ y), x.level = 0 → y.level = 1 → x.1.row = x.1.col →
      x.1 = y.1 → F₀.app _ (leEdge h).edge ∈ E)
    (S : Set (Prism.{u} n)) (hS : base n ⊆ S)
    (hS' : ∀ z ∈ S, z.level = 0 → ∀ z' : Prism.{u} n, z'.level = 0 →
      z'.1.col - z'.1.row < z.1.col - z.1.row → z' ∈ S) :
    ∃ F : nerve S ⟶ C, Partial E E' F₀ S F := by
  obtain ⟨N, hN⟩ : ∃ N, S.ncard = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing S with
  | _ N ih =>
  obtain hb | hb := (S \ base n).eq_empty_or_nonempty
  · -- On the base, the grid is given.
    have hSb (z : S) : z.val ∈ base n := by
      by_contra h
      exact Set.notMem_empty z.val (hb ▸ ⟨z.property, h⟩)
    let F := nerveMap (Subtype.val_monotone (· ∈ S)).functor ≫ F₀
    refine ⟨F, fun _ ↦ rfl, fun x y h hx hy hc ↦ ?_, fun x y h hx hy hr hc ↦ ?_,
      fun x y h hx hy hr hc ↦ ?_⟩
    · refine hE.app_leEdge_mem_of_eq F h (Subtype.ext (Prism.ext_iff'.2 ?_))
      have := hSb x
      have := hSb y
      simp only [base, Set.mem_ofPred_eq] at *
      lia
    · have hxy : x.val.1 = y.val.1 := Triangle.ext_iff'.2 ⟨hr, hc⟩
      have hd : x.val.1.row = x.val.1.col := by
        have := hSb x
        simp only [base, Set.mem_ofPred_eq] at this
        lia
      exact (congrArg (F₀.app _) (nerveMap_val_app_leEdge h)) ▸ hF₀' _ _ h hx hy hd hxy
    · have := hSb x
      have := hSb y
      simp only [base, Set.mem_ofPred_eq] at *
      lia
  · -- Remove an element of maximal length outside the base.
    obtain ⟨y, ⟨hyS, hyb⟩, hmax⟩ := Set.exists_max_image (S \ base n)
      (fun z ↦ z.1.col - z.1.row) (Set.toFinite _) hb
    obtain ⟨T, hyT, rfl⟩ : ∃ T : Set (Prism.{u} n), y ∉ T ∧ insert y T = S :=
      ⟨S \ {y}, by simp, by simpa using hyS⟩
    have hbT : base n ⊆ T := fun z hz ↦ (hS hz).resolve_left fun h ↦ hyb (h ▸ hz)
    simp only [base, Set.mem_ofPred_eq, not_or] at hyb
    have hy₀ : y.level = 0 := by
      have := y.level_lt
      lia
    have hyrc := y.1.row_le_col
    have hyn := y.1.col_le
    have hmaxT (z) (hz : z ∈ T) (hz₀ : z.level = 0) :
        z.1.col - z.1.row ≤ y.1.col - y.1.row := by
      by_cases hzb : z ∈ base n
      · simp only [base, Set.mem_ofPred_eq] at hzb
        lia
      · exact hmax z ⟨.inr hz, hzb⟩
    have hT' (z' : Prism.{u} n) (h₀ : z'.level = 0)
        (h : z'.1.col - z'.1.row < y.1.col - y.1.row) : z' ∈ T :=
      (hS' y hyS hy₀ z' h₀ h).resolve_left fun h' ↦ by
        rw [h'] at h
        exact lt_irrefl _ h
    obtain ⟨F, hF⟩ := ih T.ncard (by
      rw [← hN, Set.ncard_insert_of_notMem hyT (Set.toFinite _)]
      exact Nat.lt_succ_self _) T hbT (fun z hz hz₀ z' h₀ h ↦
        hT' z' h₀ (h.trans_le (hmaxT z hz hz₀))) rfl
    have hlt {z z' : Prism.{u} n} (h : z ≤ z')
        (h' : z.1.row + z.1.col + z.level ≠ z'.1.row + z'.1.col + z'.level) : z < z' :=
      lt_of_le_of_ne h fun h'' ↦ h' (by rw [h''])
    -- The predecessor of the new element and its two successors.
    let u : Prism.{u} n := Prism.bot (Triangle.mk y.1.row (y.1.col - 1) (by lia) (by lia))
    let b' : Prism.{u} n := Prism.bot (Triangle.mk (y.1.row + 1) y.1.col (by lia) (by lia))
    let c' : Prism.{u} n := Prism.top (Triangle.mk (y.1.row + 1) y.1.col (by lia) (by lia))
    have hu : IsGreatest (below T y) u := by
      refine ⟨⟨hT' _ rfl (by simp [u]; lia), hlt (Prism.le_iff.2 ?_) ?_⟩, fun w hw ↦ ?_⟩
      · simp only [u, Prism.bot_fst, row_mk, col_mk, Prism.level_bot]
        lia
      · simp only [u, Prism.bot_fst, row_mk, col_mk, Prism.level_bot]
        lia
      · have h₁ := Prism.le_iff.1 hw.2.le
        have h₂ := mt Prism.ext_iff'.2 hw.2.ne
        have h₃ := hmaxT w hw.1 (by lia)
        refine Prism.le_iff.2 ?_
        simp only [u, Prism.bot_fst, row_mk, col_mk, Prism.level_bot]
        lia
    have hya : y < Prism.top y.1 := hlt (Prism.le_iff.2 (by simp [hy₀])) (by simp [hy₀])
    have hyb' : y < b' := hlt (Prism.le_iff.2 (by simp [b', hy₀])) (by simp [b', hy₀])
    have hbc : b' ≤ c' := Prism.le_iff.2 (by simp [b', c'])
    have hac : Prism.top y.1 ≤ c' := Prism.le_iff.2 (by simp [c'])
    let a : above T y := ⟨Prism.top y.1, hbT (.inl rfl), hya⟩
    let b : above T y := ⟨b', hT' _ rfl (by simp [b']; lia), hyb'⟩
    let c : above T y := ⟨c', hbT (.inl rfl), hyb'.trans_le hbc⟩
    -- The elements above the new one at level `0` lie in later rows.
    have habove (w : above T y) (hw : w.val.level = 0) : y.1.row + 1 ≤ w.val.1.row := by
      have h₁ := Prism.le_iff.1 w.property.2.le
      have h₂ := mt Prism.ext_iff'.2 w.property.2.ne
      have h₃ := hmaxT w w.property.1 hw
      lia
    let χ : above T y →o Fin 3 :=
      ⟨fun w ↦ if w.val.level = 0 then 1 else if w.val.1.row = y.1.row then 0 else 2,
        fun w w' h ↦ by
        have h₁ := Prism.le_iff.1 h
        have h₂ := Prism.le_iff.1 w.property.2.le
        have h₃ := habove w
        dsimp only
        split_ifs <;> first | exact le_rfl | (exfalso; lia) | decide⟩
    have hχ (w : above T y) : χ w =
        if w.val.level = 0 then 1 else if w.val.1.row = y.1.row then 0 else 2 := rfl
    have hχ₀ (w : above T y) (h : χ w = 0) : w.val.level = 1 ∧ w.val.1.row = y.1.row := by
      have := w.val.level_lt
      rw [hχ] at h
      split_ifs at h with h₁ h₂
      · exact absurd h (by decide)
      · exact ⟨by lia, h₂⟩
      · exact absurd h (by decide)
    have hχ₁ (w : above T y) (h : χ w = 1) : w.val.level = 0 := by
      rw [hχ] at h
      split_ifs at h with h₁ h₂
      · exact h₁
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    have hχ₂ (w : above T y) (h : χ w = 2) : w.val.level = 1 ∧ w.val.1.row ≠ y.1.row := by
      have := w.val.level_lt
      rw [hχ] at h
      split_ifs at h with h₁ h₂
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨by lia, h₂⟩
    obtain ⟨G, hG, hGu, hGa, hGb⟩ := hE.exists_extension_insert hE₀ hE₀' hfac hyT F hu
      (a := a) (b := b) (c := c) hac hbc χ
      (by rw [hχ]; simp [a]) (by rw [hχ]; simp [b, b']) (by rw [hχ]; simp [c, c'])
      (fun w h ↦ Prism.le_iff.2 (by
        have h₁ := Prism.le_iff.1 w.property.2.le
        have h₂ := hχ₀ w h
        simp only [a, Prism.top_fst, Prism.level_top]
        lia))
      (fun w h ↦ Prism.le_iff.2 (by
        have h₁ := Prism.le_iff.1 w.property.2.le
        have h₂ := habove w (hχ₁ w h)
        simp only [b, b', Prism.bot_fst, row_mk, col_mk, Prism.level_bot]
        lia))
      (fun w h ↦ Prism.le_iff.2 (by
        have h₁ := Prism.le_iff.1 w.property.2.le
        have h₂ := hχ₂ w h
        simp only [c, c', Prism.top_fst, row_mk, col_mk, Prism.level_top]
        lia))
      (fun w w' h h' h'' ↦ by
        have h₁ := Prism.le_iff.1 h''
        have h₂ := hχ₀ w h
        have h₃ := hχ₁ w' h'
        lia)
      ((hF.app_leEdge hbT (hbT (.inl rfl)) (hbT (.inl rfl)) (.inl rfl) (.inl rfl) hac).symm ▸
        hF₀ _ _ hac rfl rfl rfl)
      (hF.cross ⟨b', _⟩ ⟨c', _⟩ hbc rfl rfl rfl rfl)
      (hF.app_leEdge_mem hE₀ hE₀' hbT hF₀₀ hu.1.1 (hbT (.inl rfl)) rfl rfl
        (hu.1.2.le.trans hya.le))
    have hold (x z : T) (h : x ≤ z) : G.app _ (leEdge (show Set.inclusion (Set.subset_insert y T) x
        ≤ Set.inclusion (Set.subset_insert y T) z from h)).edge = F.app _ (leEdge h).edge := by
      rw [← setMap_app_leEdge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hG]
    refine ⟨G, fun h ↦ ?_, ?_, ?_, ?_⟩
    · rw [← hF.restrict hbT, ← hG, setMap_comp_assoc]
    · rintro ⟨x, rfl | hx⟩ ⟨z, rfl | hz⟩ h hx₀ hz₀ hc
      · exact hE.app_leEdge_mem_of_eq G h rfl
      · have hbz : b' ≤ z := by
          refine Prism.le_iff.2 ?_
          have h₁ := Prism.le_iff.1 h
          have h₂ := habove ⟨z, hz, lt_of_le_of_ne h fun h' ↦ hyT (h' ▸ hz)⟩ hz₀
          simp only [b', Prism.bot_fst, row_mk, col_mk, Prism.level_bot]
          lia
        refine hE.app_leEdge_mem_of_le G
          (x := ⟨x, .inl rfl⟩) (y := ⟨b', .inr b.property.1⟩) (z := ⟨z, .inr hz⟩) hyb'.le hbz hGb ?_
        exact hold ⟨b', b.property.1⟩ ⟨z, hz⟩ hbz ▸ hF.vert _ _ hbz rfl hz₀ hc
      · -- The other elements of the same column in earlier rows are longer.
        have h₁ := Prism.le_iff.1 h
        have h₂ := hmaxT x hx hx₀
        have h₃ : x ≠ z := fun h' ↦ hyT (h' ▸ hx)
        have h₄ := mt Prism.ext_iff'.2 h₃
        dsimp only at h₁ hx₀ hz₀ hc
        lia
      · exact hold ⟨x, hx⟩ ⟨z, hz⟩ h ▸ hF.vert _ _ h hx₀ hz₀ hc
    · rintro ⟨x, rfl | hx⟩ ⟨z, rfl | hz⟩ h hx₀ hz₀ hr hc
      · exact (zero_ne_one (hx₀.symm.trans hz₀)).elim
      · obtain rfl : z = Prism.top x.1 := Prism.ext_iff'.2 ⟨hr.symm, hc.symm, hz₀⟩
        exact hGa
      · exact (zero_ne_one (hy₀.symm.trans hz₀)).elim
      · exact hold ⟨x, hx⟩ ⟨z, hz⟩ h ▸ hF.cross _ _ h hx₀ hz₀ hr hc
    · rintro ⟨x, rfl | hx⟩ ⟨z, rfl | hz⟩ h hx₀ hz₀ hr hc
      · dsimp only at hc
        lia
      · have := hmaxT z hz hz₀
        dsimp only at hr hc
        lia
      · obtain rfl : x = u := Prism.ext_iff'.2 (by
          dsimp only at hx₀ hr hc
          simp only [u, Prism.bot_fst, row_mk, col_mk, Prism.level_bot]
          lia)
        exact hGu
      · exact hold ⟨x, hx⟩ ⟨z, hz⟩ h ▸ hF.hor _ _ h hx₀ hz₀ hr hc

/-- **Factoring a triangular grid.** Let `(C, E₀)` and `(C, E)` be geometric setups on a
quasicategory with `E ⊆ E₀` such that every edge in `E₀` is an edge of `E'` followed by an edge of
`E`. A triangular grid `L` with maps in `E₀` and maps in the first coordinate in `E` receives a
homotopy from a grid `B` with maps in the first coordinate in `E` and elementary maps in the second
coordinate in `E'`, and the homotopy is constant on the diagonal. -/
theorem exists_factorization_triangle
    (hE₀ : IsGeometricSetup C E₀) (hE₀' : E ⊆ E₀)
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E₀ → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E' ∧ p.edge ∈ E)
    (L : nerve (Triangle.{u} n) ⟶ C)
    (hL₀ : ∀ (x y : Triangle.{u} n) (h : x ≤ y), L.app _ (leEdge h).edge ∈ E₀)
    (hL : ∀ (x y : Triangle.{u} n) (h : x ≤ y), x.col = y.col → L.app _ (leEdge h).edge ∈ E) :
    ∃ (B : nerve (Triangle.{u} n) ⟶ C) (H : Homotopy B L),
      (∀ {X : SSet.{u}} (j : X ⟶ nerve (Triangle.{u} n)),
        (∀ x : X _⦋0⦌, (nerveEquiv (j.app _ x)).row = (nerveEquiv (j.app _ x)).col) →
          j ▷ Δ[1] ≫ H.h = fst _ _ ≫ j ≫ L) ∧
      (∀ (x y : Triangle.{u} n) (h : x ≤ y), x.col = y.col → B.app _ (leEdge h).edge ∈ E) ∧
      ∀ (x y : Triangle.{u} n) (h : x ≤ y), x.row = y.row → y.col = x.col + 1 →
        B.app _ (leEdge h).edge ∈ E' := by
  let pr : nerve (Prism.{u} n) ⟶ nerve (Triangle.{u} n) :=
    nerveMap (show Monotone (fun z : Prism.{u} n ↦ z.1) from fun _ _ h ↦ h.1).functor
  let bt : nerve (Triangle.{u} n) ⟶ nerve (Prism.{u} n) :=
    nerveMap (show Monotone (Prism.bot (n := n)) from fun _ _ h ↦ ⟨h, le_rfl⟩).functor
  let tp : nerve (Triangle.{u} n) ⟶ nerve (Prism.{u} n) :=
    nerveMap (show Monotone (Prism.top (n := n)) from fun _ _ h ↦ ⟨h, le_rfl⟩).functor
  have hpr {x y : Prism.{u} n} (h : x ≤ y) :
      (pr ≫ L).app _ (leEdge h).edge = L.app _ (leEdge h.1).edge :=
    congrArg (L.app _) (edge_eq_of_eq ((leEdge h).map pr) _ rfl rfl)
  obtain ⟨F, hF⟩ := hE.exists_partial hE₀ hE₀' hfac (pr ≫ L) (fun x y h ↦ by
    rw [hpr]
    exact hL₀ _ _ _) (fun x y h _ _ hc ↦ by
    rw [hpr]
    exact hL _ _ _ hc) (fun x y h _ _ _ hxy ↦ by
    rw [hpr]
    exact hL _ _ _ (congrArg col hxy)) Set.univ (Set.subset_univ _) (fun _ _ _ _ _ _ ↦ trivial)
  let un : nerve (Prism.{u} n) ⟶ nerve (Set.univ : Set (Prism.{u} n)) :=
    nerveMap (show Monotone (fun z : Prism.{u} n ↦ (⟨z, trivial⟩ : (Set.univ : Set (Prism.{u} n))))
      from fun _ _ h ↦ h).functor
  have hbase : nerveMap (Subtype.val_monotone (· ∈ base n)).functor ≫ un ≫ F =
      nerveMap (Subtype.val_monotone (· ∈ base n)).functor ≫ pr ≫ L :=
    hF.restrict (Set.subset_univ _)
  -- A map to the prism with values in the base sees the given diagram.
  have hbase' {X : SSet.{u}} (g : X ⟶ nerve (Prism.{u} n))
      (hg : ∀ x : X _⦋0⦌, nerveEquiv (g.app _ x) ∈ base n) : g ≫ un ≫ F = g ≫ pr ≫ L := by
    let g' : X ⟶ nerve (base.{u} n) :=
      homOfVertex (fun x ↦ ⟨_, hg x⟩) fun _ _ e ↦ le_of_edge g e
    have hg' : g' ≫ nerveMap (Subtype.val_monotone (· ∈ base n)).functor = g :=
      hom_ext_of_preorder fun x ↦ congrArg Subtype.val (nerveEquiv_homOfVertex_app _ _ x)
    rw [← hg', Category.assoc, hbase, Category.assoc]
  have hcyl (x : nerve (Triangle.{u} n) _⦋0⦌) :
      nerveEquiv (bt.app _ x) ≤ nerveEquiv (tp.app _ x) := ⟨le_rfl, Fin.zero_le _⟩
  have htop : tp ≫ un ≫ F = L := (hbase' tp fun _ ↦ .inl rfl).trans rfl
  refine ⟨bt ≫ un ≫ F, Homotopy.mk' (cylinderOfLE bt tp hcyl ≫ un ≫ F) ?_ ?_, fun j hj ↦ ?_,
    fun x y h hc ↦ ?_, fun x y h hr hc ↦ ?_⟩
  · rw [← homotopyOfLE_h, ← Category.assoc, Homotopy.h₀]
  · rw [← homotopyOfLE_h, ← Category.assoc, Homotopy.h₁, htop]
  · have hc : cylinderOfLE bt tp hcyl ≫ pr = fst _ _ := hom_ext_of_preorder fun x ↦ by
      refine (congrArg (fun z : Prism.{u} n ↦ z.1) (nerveEquiv_cylinderOfLE_app bt tp hcyl x)).trans
        ?_
      split_ifs <;> rfl
    rw [Homotopy.mk'_h, ← Category.assoc, hbase', Category.assoc, reassoc_of% hc,
      whiskerRight_fst_assoc]
    intro x
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveEquiv_cylinderOfLE_app]
    split_ifs
    · exact .inr (hj _)
    · exact .inl rfl
  · exact (congrArg (F.app _) (edge_eq_of_eq ((leEdge h).map (bt ≫ un)) _ rfl rfl)) ▸
      hF.vert ⟨Prism.bot x, trivial⟩ ⟨Prism.bot y, trivial⟩ ⟨h, le_rfl⟩ rfl rfl hc
  · exact (congrArg (F.app _) (edge_eq_of_eq ((leEdge h).map (bt ≫ un)) _ rfl rfl)) ▸
      hF.hor ⟨Prism.bot x, trivial⟩ ⟨Prism.bot y, trivial⟩ ⟨h, le_rfl⟩ rfl rfl hr hc

end SSet.IsGeometricSetup
