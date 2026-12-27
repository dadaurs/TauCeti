/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Entry

/-!
# Gluing tuples from their entries

Let `B : P ⥤ Fin_*ᵒᵖ` be a diagram of finite pointed sets, `U` a sieve of `P` and `x i`, for
`i : ι`, compatible choices of elements over `U` which exhaust the elements over `U` other than the
basepoints (`SSet.tuple.IsEntryCover`). A diagram of tuples over `B` is the same as a diagram over
the objects outside `U` together with, for every `i`, an extension of it to `P` whose tuples at the
objects of `U` have length one: see `SSet.tuple.exists_eq_entry` and `SSet.tuple.ext_entry`.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.4.1.5.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet.tuple

open finPointedOp

variable {P : Type u} [SmallCategory P] {C : SSet.{u}}

/-- The simplices of the nerve of `P` whose vertices are not in `U`. -/
def avoid (U : P → Prop) : (nerve P).Subcomplex where
  obj _ := {s | ∀ j, ¬ U (s.obj j)}
  map θ _ hs j := hs (θ.unop.toOrderHom j)

/-- A family of compatible choices of elements which exhausts the elements over `U` other than the
basepoints. -/
structure IsEntryCover (B : P ⥤ FinPointed.{u}ᵒᵖ) (U : P → Prop) {ι : Type*} (x : ι → P → ℕ) :
    Prop where
  down {v w : P} (f : v ⟶ w) : U w → U v
  isEntry (i : ι) : IsEntry B U (x i)
  existsUnique {v : P} (hv : U v) {a : ℕ} (ha : a < (B.obj v).unop.len + 1) (ha₀ : a ≠ 0) :
    ∃! i, x i v = a

namespace IsEntryCover

variable {B : P ⥤ FinPointed.{u}ᵒᵖ} {U : P → Prop} {ι : Type*} {x : ι → P → ℕ}

/-- A simplex outside `avoid U` starts in `U`. -/
lemma mem_zero (H : IsEntryCover B U x) {n : SimplexCategoryᵒᵖ} {s : (nerve P).obj n}
    (hs : s ∉ (avoid U).obj n) : U (s.obj 0) := by
  obtain ⟨j, hj⟩ : ∃ j, U (s.obj j) := by simpa [avoid] using hs
  exact H.down (s.map (homOfLE (Fin.zero_le j))) hj

/-- A compatible choice of elements over a simplex outside `avoid U` is given by an entry. -/
lemma existsUnique_entry (H : IsEntryCover B U x) {n : SimplexCategoryᵒᵖ} {s : (nerve P).obj n}
    (hs : s ∉ (avoid U).obj n) {y : Fin (n.unop.len + 1) → ℕ}
    (hy : IsSection ((nerveMap B).app n s) y) :
    ∃! i, ∀ j, U (s.obj j) → y j = x i (s.obj j) := by
  have hlt (j) : y j < (B.obj (s.obj j)).unop.len + 1 := by
    rw [← (hy (le_refl j)).1]
    exact FinPointed.Hom.act_lt _ _
  obtain ⟨i, hi, hi'⟩ := H.existsUnique (H.mem_zero hs) (hlt 0) (hy (le_refl 0)).2
  refine ⟨i, fun j hj ↦ ?_, fun i' h ↦ hi' i' (h 0 (H.mem_zero hs)).symm⟩
  exact (H.isEntry i).eq_of_act_eq (s.map (homOfLE (Fin.zero_le j))) hj _ (hlt j)
    ((hy (Fin.zero_le j)).1.trans hi.symm)

open scoped Classical in
/-- The elements of the entry `i` over a simplex given by elements of `B`. -/
lemma isSection_entry (H : IsEntryCover B U x) {n : SimplexCategoryᵒᵖ} {s : (nerve P).obj n}
    {y : Fin (n.unop.len + 1) → ℕ} (hy : IsSection ((nerveMap B).app n s) y) {i : ι}
    (hi : ∀ j, U (s.obj j) → y j = x i (s.obj j)) :
    IsSection ((nerveMap (H.isEntry i).functor).app n s)
      (fun j ↦ if U (s.obj j) then 1 else y j) := by
  intro j k hjk
  let f := s.map (homOfLE hjk)
  have hlt : (if U (s.obj k) then 1 else y k) < IsEntry.card B U (s.obj k) + 1 := by
    split_ifs with hk
    · rw [IsEntry.card_of_mem hk]
      decide
    · rw [IsEntry.card_of_notMem hk, ← (hy (le_refl k)).1]
      exact FinPointed.Hom.act_lt _ _
  have e : (B.map f).unop.act (y k) = y j := (hy hjk).1
  have e₁ : act ((nerveMap (H.isEntry i).functor).app n s) hjk
      (if U (s.obj k) then 1 else y k) = IsEntry.fn B U (x i) f _ :=
    (H.isEntry i).act_functor_map f hlt
  rw [e₁]
  by_cases hk : U (s.obj k)
  · have hj := H.down f hk
    simp only [hk, hj, ite_true]
    exact ⟨IsEntry.fn_of_mem f hk 1, one_ne_zero⟩
  by_cases hj : U (s.obj j)
  · simp only [hk, hj, ite_true, ite_false]
    exact ⟨IsEntry.fn_of_mem_of_notMem f hk hj (e.trans (hi j hj)), one_ne_zero⟩
  · simp only [hk, hj, ite_false]
    exact ⟨(IsEntry.fn_of_notMem f hk hj _).trans e, (hy hjk).2⟩

/-- The map from the elements of an entry to those of `B`. -/
noncomputable def incl (H : IsEntryCover B U x) (i : ι) :
    elements (K := nerve P) (nerveMap (H.isEntry i).functor) ⟶
      elements (K := nerve P) (nerveMap B) :=
  (isReindexing_nerveMap (𝟭 P) (H.isEntry i)).elements

open scoped Classical in
lemma incl_app (H : IsEntryCover B U x) (i : ι) {n : SimplexCategoryᵒᵖ}
    (p : (elements (K := nerve P) (nerveMap (H.isEntry i).functor)).obj n) :
    ((H.incl i).app n p).val = (p.val.fst, fun j ↦
      if U (p.val.fst.obj j) then x i (p.val.fst.obj j) else p.val.snd j) :=
  rfl

lemma eq_one_of_mem (H : IsEntryCover B U x) {i : ι} {n : SimplexCategoryᵒᵖ}
    (p : (elements (K := nerve P) (nerveMap (H.isEntry i).functor)).obj n)
    {j : Fin (n.unop.len + 1)} (hj : U (p.val.fst.obj j)) : p.val.snd j = 1 := by
  have h := p.property (le_refl j)
  have h' : p.val.snd j < IsEntry.card B U (p.val.fst.obj j) + 1 := by
    rw [← h.1]
    exact FinPointed.Hom.act_lt _ _
  rw [IsEntry.card_of_mem hj] at h'
  have := h.2
  omega

/-- The elements of `B` over a simplex outside `avoid U` come from exactly one entry. -/
lemma existsUnique_incl (H : IsEntryCover B U x) {n : SimplexCategoryᵒᵖ}
    (e : (elements (K := nerve P) (nerveMap B)).obj n) (he : e.val.fst ∉ (avoid U).obj n) :
    ∃! p : Σ i, (elements (K := nerve P) (nerveMap (H.isEntry i).functor)).obj n,
      (H.incl p.fst).app n p.snd = e := by
  classical
  obtain ⟨⟨s, y⟩, hy⟩ := e
  obtain ⟨i, hi, hi'⟩ := H.existsUnique_entry he hy
  refine ⟨⟨i, ⟨(s, _), H.isSection_entry hy hi⟩⟩, Subtype.ext ?_, ?_⟩
  · refine (H.incl_app i _).trans (Prod.ext rfl (funext fun j ↦ ?_))
    change (if U (s.obj j) then x i (s.obj j) else if U (s.obj j) then 1 else y j) = y j
    by_cases hj : U (s.obj j)
    · simp only [hj, ite_true]
      exact (hi j hj).symm
    · simp only [hj, ite_false]
  · rintro ⟨i', p⟩ hp
    have hp' := (H.incl_app i' p).symm.trans (congrArg Subtype.val hp)
    obtain rfl : p.val.fst = s := congrArg Prod.fst hp'
    have hy' (j) := congrFun (congrArg Prod.snd hp') j
    dsimp only at hy'
    obtain rfl : i' = i := hi' i' fun j hj ↦ by
      refine (hy' j).symm.trans ?_
      change U (p.val.fst.obj j) at hj
      simp only [hj, ite_true]
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))))
    change _ = (if U (p.val.fst.obj j) then 1 else y j)
    by_cases hj : U (p.val.fst.obj j)
    · simp only [hj, ite_true]
      exact H.eq_one_of_mem p hj
    · have := hy' j
      simp only [hj, ite_false] at this ⊢
      exact this

end IsEntryCover

variable {B : P ⥤ FinPointed.{u}ᵒᵖ} {U : P → Prop} {ι : Type*} {x : ι → P → ℕ}

/-- The entries of a diagram of tuples, in terms of the maps from the elements. -/
lemma entry_eq_mk (H : IsEntryCover B U x) (F : nerve P ⟶ tuple C)
    (hF : F ≫ proj C = nerveMap B) (i : ι) :
    entry (𝟭 P) F hF (H.isEntry i) =
      mk (K := nerve P) (nerveMap (H.isEntry i).functor) (H.incl i ≫ evalOver F hF) := by
  have : ∀ (b : nerve P ⟶ finPointedOp.{u}) (hb : F ≫ proj C = b)
      (h : IsReindexing (P := nerve P) (F ≫ proj C) (nerveMap (𝟭 P))
        (nerveMap (H.isEntry i).functor) (entryMap U (x i)))
      (h' : IsReindexing (P := nerve P) b (nerveMap (𝟭 P)) (nerveMap (H.isEntry i).functor)
        (entryMap U (x i))),
      reindex h =
        mk (K := nerve P) (nerveMap (H.isEntry i).functor) (h'.elements ≫ evalOver F hb) := by
    rintro b rfl h h'
    rfl
  exact this _ hF _ _

private lemma ev_congr₂ {n : SimplexCategoryᵒᵖ} {s t : (tuple C).obj n} (hst : s = t)
    {y z : Fin (n.unop.len + 1) → ℕ} (hyz : y = z) (h : IsSection ((proj C).app n s) y)
    (h' : IsSection ((proj C).app n t) z) : ev s y h = ev t z h' := by
  subst hst hyz
  rfl

private lemma mk_injective {K : SSet.{u}} {b : K ⟶ finPointedOp.{u}} {f f' : elements b ⟶ C}
    (h : mk b f = mk b f') : f = f' := by
  have (g : K ⟶ tuple C) (hg : g = mk b f') (hg' : g ≫ proj C = b) : evalOver g hg' = f' := by
    subst hg
    exact evalOver_mk b f'
  exact (evalOver_mk b f).symm.trans (this _ h _)

/-- **Gluing a diagram of tuples from its entries.** -/
theorem exists_eq_entry (H : IsEntryCover B U x) (G₀ : (avoid U : SSet) ⟶ tuple C)
    (h₀ : (avoid U).ι ≫ nerveMap B = G₀ ≫ proj C) (G : ι → (nerve P ⟶ tuple C))
    (hG : ∀ i, G i ≫ proj C = nerveMap (H.isEntry i).functor)
    (hG₀ : ∀ i, (avoid U).ι ≫ G i = G₀) :
    ∃ (F : nerve P ⟶ tuple C) (hF : F ≫ proj C = nerveMap B), (avoid U).ι ≫ F = G₀ ∧
      ∀ i, entry (𝟭 P) F hF (H.isEntry i) = G i := by
  obtain ⟨F, hF, hF₀, hF'⟩ := exists_extension_of_existsUnique G₀ h₀
    (fun i ↦ elements (K := nerve P) (nerveMap (H.isEntry i).functor)) H.incl
    (fun n e he ↦ H.existsUnique_incl e he) (fun i ↦ evalOver (G i) (hG i)) fun i ↦ by
      classical
      ext n p
      have hs : (G i).app n p.val.val.fst = G₀.app n ⟨p.val.val.fst, p.property⟩ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (hG₀ i) n) ⟨p.val.val.fst, p.property⟩
      refine ev_congr₂ hs (funext fun j ↦ ?_) _ _
      have hj : ¬ U (p.val.val.fst.obj j) := p.property j
      change _ = (if U (p.val.val.fst.obj j) then x i (p.val.val.fst.obj j) else _)
      simp only [hj, ite_false]
      rfl
  refine ⟨F, hF, hF₀, fun i ↦ ?_⟩
  rw [entry_eq_mk H, hF', mk_evalOver]

/-- A diagram of tuples is determined by its entries and by its restriction to the objects
outside `U`. -/
theorem ext_entry (H : IsEntryCover B U x) {F F' : nerve P ⟶ tuple C}
    (hF : F ≫ proj C = nerveMap B) (hF' : F' ≫ proj C = nerveMap B)
    (h₀ : (avoid U).ι ≫ F = (avoid U).ι ≫ F')
    (h : ∀ i, entry (𝟭 P) F hF (H.isEntry i) = entry (𝟭 P) F' hF' (H.isEntry i)) : F = F' := by
  have e (i) : H.incl i ≫ evalOver F hF = H.incl i ≫ evalOver F' hF' := by
    have := h i
    rw [entry_eq_mk H, entry_eq_mk H] at this
    exact mk_injective this
  suffices evalOver F hF = evalOver F' hF' by
    rw [← mk_evalOver F hF, this, mk_evalOver]
  ext n s
  by_cases hs : s.val.fst ∈ (avoid U).obj n
  · exact ev_congr (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) ⟨s.val.fst, hs⟩) _
  · obtain ⟨⟨i, p⟩, rfl, -⟩ := H.existsUnique_incl s hs
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e i) n) p

end SSet.tuple
