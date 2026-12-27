/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Fill
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.CartesianTransport
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Interval diagrams extending an outer horn

A diagram on the poset of intervals in `{0, …, n + 2}` which extends a simplex of correspondences on
the outer horn `Λ[n + 2, 0]` is itself a simplex of correspondences if it sends the edges from
`[0, 1]` to `[1, 1]` and from `[0, n + 2]` to `[1, n + 2]` to equivalences
(`SSet.properIntervals.Valid.mem_and_cartesian`). The edges and rectangles which are not in the horn
have `1` as an endpoint, and comparing the intervals `[1, j]` with `[0, j]` replaces them by edges
and rectangles in the horn.
-/

public section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet.properIntervals

variable {α : Type} [LinearOrder α] {i i' k j l r : α} {C A : SSet.{u}}

/-- The family of boxes obtained by moving the first corner. -/
private def cube (h : i ≤ i') (h' : i' ≤ k) (e : k ≤ j) (g : j ≤ l) :
    (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve (Poset.{u} α) where
  app _ := ↾fun t ↦ (show Monotone (fun a ↦
    pt (pair h' (t.1.1.down.toOrderHom a) ⊓
        (if t.1.1.down.toOrderHom a = 0 then pair h (t.2.down.toOrderHom a) else k))
      (pair g (t.1.2.down.toOrderHom a).rev)
      ((inf_le_left.trans ((pair h').monotone (Fin.le_last _))).trans
        (e.trans ((pair g).monotone (Fin.zero_le _))))) from
    fun x y w ↦ ⟨by
      have h₁ := t.1.1.down.toOrderHom.monotone w
      have h₂ := (pair h).monotone (t.2.down.toOrderHom.monotone w)
      have h₃ := (pair h').monotone h₁
      refine inf_le_inf h₃ ?_
      split_ifs with h₄ h₅ h₅
      · exact h₂
      · exact ((pair h).monotone (Fin.le_last _)).trans h'
      · exact absurd (le_antisymm (h₁.trans h₅.le) (Fin.zero_le _)) h₄
      · exact le_rfl,
      (pair g).monotone (Fin.rev_le_rev.mpr (t.1.2.down.toOrderHom.monotone w))⟩).functor
  naturality _ _ _ := rfl

/-- A horizontal edge of length zero is sent to an equivalence. -/
lemma isEquivalence_step_refl (p : nerve (Poset.{u} α) ⟶ C) (e : i ≤ j) :
    (Edge.mk' (yonedaEquiv (step (le_refl i) e ≫ p))).IsEquivalence := by
  let x : (nerve (Poset.{u} α)) _⦋0⦌ := nerveEquiv.symm (pt i j e)
  have h : step.{u} (le_refl i) e = const x := by
    refine nerve.hom_ext_of_preorder fun v ↦ ?_
    obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases v <;> rfl
  rw [h, const_comp]
  exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id (p.app _ x))
    (e' := Edge.mk' (yonedaEquiv (const (p.app _ x))))
    (σ_zero_eq_yonedaEquiv_const (p.app _ x))).1 (Edge.isEquivalence_id _)

/-- Moving the first corner along edges sent to equivalences does not change whether a coordinate
rectangle is Cartesian. -/
theorem isPullbackSquare_box_iff [Quasicategory C] (p : nerve (Poset.{u} α) ⟶ C)
    (h : i ≤ i') (h' : i' ≤ k) (e : k ≤ j) (g : j ≤ l)
    (hj : (Edge.mk' (yonedaEquiv (step h (h'.trans e) ≫ p))).IsEquivalence)
    (hl : (Edge.mk' (yonedaEquiv (step h (h'.trans (e.trans g)) ≫ p))).IsEquivalence) :
    IsPullbackSquare (box (h.trans h') e g ≫ p) ↔ IsPullbackSquare (box h' e g ≫ p) := by
  let H : Homotopy (box (h.trans h') e g ≫ p) (box h' e g ≫ p) :=
    .mk' (cube h h' e g ≫ p) (by
      rw [← Category.assoc]
      congr 1
      refine nerve.hom_ext_of_preorder fun v ↦ ?_
      obtain ⟨v₁, v₂⟩ := v
      obtain ⟨v₁, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₁
      obtain ⟨v₂, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₂
      refine ULift.ext (OrderDual.ofDual.injective (NonemptyInterval.toProd_injective
        (Prod.ext ?_ rfl)))
      fin_cases v₁
      · exact inf_eq_right.2 h
      · exact inf_idem k) (by
      rw [← Category.assoc]
      congr 1
      refine nerve.hom_ext_of_preorder fun v ↦ ?_
      obtain ⟨v₁, v₂⟩ := v
      obtain ⟨v₁, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₁
      obtain ⟨v₂, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₂
      refine ULift.ext (OrderDual.ofDual.injective (NonemptyInterval.toProd_injective
        (Prod.ext ?_ rfl)))
      fin_cases v₁
      · exact inf_idem i'
      · exact inf_idem k)
  refine Homotopy.isPullbackSquare_iff_of_isEquivalence H fun x ↦ ?_
  obtain ⟨v₁, v₂⟩ := x
  obtain ⟨v₁, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₁
  obtain ⟨v₂, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₂
  have key {s : (nerve (Poset.{u} α)) _⦋1⦌} {t : Δ[1] ⟶ nerve (Poset.{u} α)}
      (h₀ : s.obj 0 = (yonedaEquiv t).obj 0) (h₁ : s.obj 1 = (yonedaEquiv t).obj 1)
      (ht : (Edge.mk' (yonedaEquiv (t ≫ p))).IsEquivalence) :
      (Edge.mk' (p.app _ s)).IsEquivalence := by
    have : s = yonedaEquiv t := ComposableArrows.ext₁ h₀ h₁ (Subsingleton.elim _ _)
    subst this
    exact ht
  have hv : verticalEdge ((stdSimplex.obj₀Equiv.symm v₁, stdSimplex.obj₀Equiv.symm v₂) :
      (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) =
      ((Δ[1] ⊗ Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm v₁, stdSimplex.obj₀Equiv.symm v₂),
        stdSimplex.edge 1 0 1 (by decide)) := Prod.ext (verticalEdge_fst _) (verticalEdge_snd _)
  change (Edge.mk' (p.app _ ((cube h h' e g).app _ _))).IsEquivalence
  rw [hv]
  fin_cases v₁
  · have aux (b : α) (hb : i' ≤ b) (s : (nerve (Poset.{u} α)) _⦋1⦌)
        (h₀ : s.obj 0 = pt (i' ⊓ i) b (inf_le_left.trans hb))
        (h₁ : s.obj 1 = pt (i' ⊓ i') b (inf_le_left.trans hb))
        (ht : (Edge.mk' (yonedaEquiv (step h hb ≫ p))).IsEquivalence) :
        (Edge.mk' (p.app _ s)).IsEquivalence := by
      refine key (h₀.trans ?_) (h₁.trans ?_) ht
      · exact ULift.ext (OrderDual.ofDual.injective (NonemptyInterval.toProd_injective
          (Prod.ext (inf_eq_right.2 h) rfl)))
      · exact ULift.ext (OrderDual.ofDual.injective (NonemptyInterval.toProd_injective
          (Prod.ext (inf_idem i') rfl)))
    fin_cases v₂
    · exact aux l _ _ rfl rfl hl
    · exact aux j _ _ rfl rfl hj
  · have aux (b : α) (hb : k ≤ b) (s : (nerve (Poset.{u} α)) _⦋1⦌)
        (hs : ∀ a, s.obj a = pt (k ⊓ k) b (inf_le_left.trans hb)) :
        (Edge.mk' (p.app _ s)).IsEquivalence := by
      have h' : pt.{u} (k ⊓ k) b (inf_le_left.trans hb) = pt k b hb :=
        ULift.ext (OrderDual.ofDual.injective (NonemptyInterval.toProd_injective
          (Prod.ext (inf_idem k) rfl)))
      exact key (t := step (le_refl k) hb) ((hs 0).trans h') ((hs 1).trans h')
        (isEquivalence_step_refl p hb)
    fin_cases v₂
    · exact aux l (e.trans g) _ fun a ↦ by fin_cases a <;> rfl
    · exact aux j e _ fun a ↦ by fin_cases a <;> rfl

lemma edgeFst_box_one (p : nerve (Poset.{u} α) ⟶ C) (h : i ≤ k) (e : k ≤ j) (g : j ≤ l) :
    (square.edgeFst (box h e g ≫ p) 1).edge = yonedaEquiv (step h e ≫ p) := by
  rw [square.edgeFst_edge, ← Category.assoc]
  congr 2

lemma edgeFst_box_zero (p : nerve (Poset.{u} α) ⟶ C) (h : i ≤ k) (e : k ≤ j) (g : j ≤ l) :
    (square.edgeFst (box h e g ≫ p) 0).edge = yonedaEquiv (step h (e.trans g) ≫ p) := by
  rw [square.edgeFst_edge, ← Category.assoc]
  congr 2

/-- If one horizontal edge of a coordinate rectangle is an equivalence, the rectangle is Cartesian
if and only if the other one is. -/
lemma isPullbackSquare_box_iff_isEquivalence [Quasicategory C] (p : nerve (Poset.{u} α) ⟶ C)
    (h : i ≤ k) (e : k ≤ j) (g : j ≤ l)
    (hj : (Edge.mk' (yonedaEquiv (step h e ≫ p))).IsEquivalence) :
    IsPullbackSquare (box h e g ≫ p) ↔
      (Edge.mk' (yonedaEquiv (step h (e.trans g) ≫ p))).IsEquivalence :=
  (square.isPullbackSquare_iff_isEquivalence_edgeFst ((Edge.isEquivalence_iff_of_edge_eq
    (e' := Edge.mk' _) (edgeFst_box_one p h e g)).2 hj)).trans
      (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _) (edgeFst_box_zero p h e g))

/-- In a geometric setup, an edge is admissible if its composite with an equivalence is. -/
lemma _root_.SSet.IsGeometricSetup.mem_of_isEquivalence_of_compStruct [Quasicategory C]
    {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E) {x y z : C _⦋0⦌} {a : C.Edge x y}
    {b : C.Edge y z} {c : C.Edge x z} (t : Edge.CompStruct a b c) (ha : a.IsEquivalence)
    (hc : c.edge ∈ E) : b.edge ∈ E := by
  have hi : ha.invStruct.inv.IsEquivalence :=
    Edge.InvStruct.isEquivalence ⟨_, ha.invStruct.invHomId, ha.invStruct.homInvId⟩
  obtain ⟨d, ⟨s⟩⟩ := ha.invStruct.inv.exists_compStruct c
  refine hE.mem_of_homMk_eq ?_ (hE.mem_of_compStruct s (hE.mem_of_isEquivalence _ hi) hc)
  rw [← HomotopyCategory.homMk_comp_homMk s, ← HomotopyCategory.homMk_comp_homMk t,
    ← Category.assoc, HomotopyCategory.homMk_comp_homMk ha.invStruct.invHomId,
    HomotopyCategory.homMk_id, Category.id_comp]

/-- A coordinate rectangle none of whose four endpoints is `r` lies in the horn. -/
lemma range_box_le_hornSupport {r₀ : α} (h : i ≤ k) (e : k ≤ j) (g : j ≤ l) (hr : r ≠ r₀)
    (hi : i ≠ r) (hk : k ≠ r) (hj : j ≠ r) (hl : l ≠ r) :
    Subcomplex.range (box.{u} h e g) ≤ hornSupport r₀ := by
  rintro _ _ ⟨s, rfl⟩
  refine ⟨r, hr, fun a ↦ ⟨?_, ?_⟩⟩
  · change (if _ then i else k) ≠ r
    split <;> assumption
  · change (if _ then j else l) ≠ r
    split <;> assumption

/-- A horizontal edge none of whose three endpoints is `r` lies in the horn. -/
lemma range_step_le_hornSupport_of_ne {r₀ : α} (h : i ≤ j) (e : j ≤ l) (hr : r ≠ r₀)
    (hi : i ≠ r) (hj : j ≠ r) (hl : l ≠ r) :
    Subcomplex.range (step.{u} h e) ≤ hornSupport r₀ := by
  rintro _ _ ⟨s, rfl⟩
  refine ⟨r, hr, fun a ↦ ⟨?_, hl⟩⟩
  change (if _ then i else j) ≠ r
  split <;> assumption

section

variable {n : ℕ} {E : Set (C _⦋1⦌)} {u : A ⟶ nerve (Poset.{u} (Fin (n + 3)))} [Mono u] {f : A ⟶ C}
  {p : nerve (Poset.{u} (Fin (n + 3))) ⟶ C}

lemma Valid.isPullbackSquare_box (H : Valid E u f) (hu : hornSupport 0 ≤ Subcomplex.range u)
    (hp : u ≫ p = f) {i k j l r : Fin (n + 3)} (h : i ≤ k) (e : k ≤ j) (g : j ≤ l) (hr : r ≠ 0)
    (hi : i ≠ r) (hk : k ≠ r) (hj : j ≠ r) (hl : l ≠ r) : IsPullbackSquare (box h e g ≫ p) := by
  obtain ⟨s, hs⟩ := (Subcomplex.exists_comp_eq_iff_range_le _ _).mpr
    ((range_box_le_hornSupport h e g hr hi hk hj hl).trans hu)
  rw [← hs, Category.assoc, hp]
  exact H.square _ _ _ _ hs

lemma Valid.step_mem_of_ne (H : Valid E u f) (hu : hornSupport 0 ≤ Subcomplex.range u)
    (hp : u ≫ p = f) {i j l r : Fin (n + 3)} (h : i ≤ j) (e : j ≤ l) (hr : r ≠ 0)
    (hi : i ≠ r) (hj : j ≠ r) (hl : l ≠ r) : yonedaEquiv (step h e ≫ p) ∈ E := by
  obtain ⟨s, hs⟩ := (Subcomplex.exists_comp_eq_iff_range_le _ _).mpr
    ((range_step_le_hornSupport_of_ne h e hr hi hj hl).trans hu)
  rw [← hs, Category.assoc, hp]
  exact H.mem _ _ _ hs

variable [Quasicategory C]

/-- In a horn, if the edge `t` from `[0, 1]` to `[1, 1]` is an equivalence, so is the edge `t'` from
`[0, m]` to `[1, m]` for every `m ≥ 1` such that the face opposite to some `r` contains `0`, `1` and
`m`. -/
lemma Valid.isEquivalence_of_isEquivalence (H : Valid E u f)
    (hu : hornSupport 0 ≤ Subcomplex.range u) {m r : Fin (n + 3)} (hm : 1 ≤ m) (hr : r ≠ 0)
    (hr₁ : 1 ≠ r) (hmr : m ≠ r) {t t' : Δ[1] ⟶ A} (ht : t ≫ u = step (Fin.zero_le 1) le_rfl)
    (ht' : t' ≫ u = step (Fin.zero_le 1) hm)
    (h : (Edge.mk' (yonedaEquiv (t ≫ f))).IsEquivalence) :
    (Edge.mk' (yonedaEquiv (t' ≫ f))).IsEquivalence := by
  obtain ⟨s, hs⟩ := (Subcomplex.exists_comp_eq_iff_range_le _ _).mpr
    ((range_box_le_hornSupport.{u} (Fin.zero_le 1) le_rfl hm hr hr.symm hr₁ hr₁ hmr).trans hu)
  have e₁ : (square.edgeFst (s ≫ f) 1).edge = yonedaEquiv (t ≫ f) := by
    rw [square.edgeFst_edge, ← Category.assoc]
    congr 2
    rw [← cancel_mono u, Category.assoc, hs, ht]
    rfl
  have e₀ : (square.edgeFst (s ≫ f) 0).edge = yonedaEquiv (t' ≫ f) := by
    rw [square.edgeFst_edge, ← Category.assoc]
    congr 2
    rw [← cancel_mono u, Category.assoc, hs, ht']
    rfl
  refine (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _) e₀).1 ?_
  exact (square.isPullbackSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _) e₁).2 h)).1 (H.square _ _ _ s hs)

/-- If the edge from `[0, 1]` to `[1, 1]` is an equivalence, so is the edge from `[0, m]` to
`[1, m]` for every `m ≥ 1` such that the face opposite to some `r` contains `0`, `1` and `m`. -/
lemma Valid.isEquivalence_step (H : Valid E u f) (hu : hornSupport 0 ≤ Subcomplex.range u)
    (hp : u ≫ p = f) (h₁ : (Edge.mk' (yonedaEquiv (step (Fin.zero_le 1) le_rfl ≫ p))).IsEquivalence)
    {m r : Fin (n + 3)} (hm : 1 ≤ m) (hr : r ≠ 0) (hr₁ : 1 ≠ r) (hmr : m ≠ r) :
    (Edge.mk' (yonedaEquiv (step (Fin.zero_le 1) hm ≫ p))).IsEquivalence :=
  (isPullbackSquare_box_iff_isEquivalence p (Fin.zero_le 1) le_rfl hm h₁).1
    (H.isPullbackSquare_box hu hp (Fin.zero_le 1) le_rfl hm hr hr.symm hr₁ hr₁ hmr)

/-- An extension of an outer horn of correspondences to all intervals is a correspondence if it
sends the edges from `[0, 1]` to `[1, 1]` and from `[0, n + 2]` to `[1, n + 2]` to equivalences. -/
theorem Valid.mem_and_cartesian (H : Valid E u f) (hE : IsGeometricSetup C E)
    (hu : hornSupport 0 ≤ Subcomplex.range u) (hp : u ≫ p = f)
    (h₁ : (Edge.mk' (yonedaEquiv (step (Fin.zero_le 1) le_rfl ≫ p))).IsEquivalence)
    (h₂ : (Edge.mk' (yonedaEquiv
      (step (Fin.zero_le 1) (Fin.le_last (1 : Fin (n + 3))) ≫ p))).IsEquivalence) :
    (∀ ⦃i j l : Fin (n + 3)⦄ (h : i ≤ j) (e : j ≤ l), yonedaEquiv (step h e ≫ p) ∈ E) ∧
      Cartesian p := by
  have hfirst {m : Fin (n + 3)} (hm : 1 ≤ m) :
      (Edge.mk' (yonedaEquiv (step (Fin.zero_le 1) hm ≫ p))).IsEquivalence := by
    by_cases h : m = Fin.last _
    · subst h
      exact h₂
    · exact H.isEquivalence_step hu hp h₁ hm (r := Fin.last _) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) h
  refine ⟨fun i j l h e ↦ properIntervals.step_mem hE (fun i l g ↦ ?_) h e, fun i k j l h e g ↦ ?_⟩
  · by_cases hr : ∃ r : Fin (n + 3), r ≠ 0 ∧ i ≠ r ∧ l ≠ r
    · obtain ⟨r, hr, hi, hl⟩ := hr
      exact H.step_mem_of_ne hu hp g le_rfl hr hi hl hl
    · have hr' (r : Fin (n + 3)) (h₀ : r ≠ 0) (h : i ≠ r) : l = r := by
        by_contra hl
        exact hr ⟨r, h₀, h, hl⟩
      obtain ⟨t, ht⟩ : ∃ t : Fin (n + 3), t.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
      have h₀' : ((0 : Fin (n + 3)) : ℕ) = 0 := rfl
      have h₁' : ((1 : Fin (n + 3)) : ℕ) = 1 := rfl
      have hr₁ := hr' 1
      have hr₂ := hr' t
      have hg : i.val ≤ l.val := g
      simp only [ne_eq, Fin.ext_iff] at hr₁ hr₂
      have hi : i = 1 := Fin.ext (by omega)
      have hl : 1 < l := Fin.lt_def.2 (by have := congrArg Fin.val hi; omega)
      subst hi
      obtain ⟨_, _, _, a, b, c, ⟨t⟩, ha, hb, hc⟩ := exists_compStruct_step p (Fin.zero_le 1) g
      have ha' : a.IsEquivalence :=
        (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _) ha).2 (hfirst g)
      have hc' : c.edge ∈ E := hc ▸ H.step_mem_of_ne hu hp _ le_rfl (r := 1) (by simp) (by simp)
        hl.ne' hl.ne'
      exact hb ▸ hE.mem_of_isEquivalence_of_compStruct t ha' hc'
  · rcases eq_or_ne i k with rfl | hik
    · exact isPullbackSquare_equal_left p e g
    have hik' : i < k := lt_of_le_of_ne h hik
    by_cases hi : i = 0
    · subst hi
      by_cases hk : k = 1
      · subst hk
        exact (isPullbackSquare_box_iff_isEquivalence p h e g (hfirst e)).2 (hfirst _)
      · have hk' : 1 < k := lt_of_le_of_ne (Fin.one_le_of_ne_zero hik.symm) (Ne.symm hk)
        exact H.isPullbackSquare_box hu hp h e g (r := 1) (by simp) (by simp) hk
          (hk'.trans_le e).ne' (hk'.trans_le (e.trans g)).ne'
    · by_cases hi₁ : i = 1
      · subst hi₁
        refine (isPullbackSquare_box_iff p (Fin.zero_le 1) h e g (hfirst _) (hfirst _)).1 ?_
        exact H.isPullbackSquare_box hu hp _ e g (r := 1) (by simp) (by simp) hik.symm
          (hik'.trans_le e).ne' (hik'.trans_le (e.trans g)).ne'
      · have hi' : 1 < i := lt_of_le_of_ne (Fin.one_le_of_ne_zero hi) (Ne.symm hi₁)
        exact H.isPullbackSquare_box hu hp h e g (r := 1) (by simp) hi₁ (hi'.trans hik').ne'
          (hi'.trans_le (h.trans e)).ne' (hi'.trans_le (h.trans (e.trans g))).ne'

end

end SSet.properIntervals
