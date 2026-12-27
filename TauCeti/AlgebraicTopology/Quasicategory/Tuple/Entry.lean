/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Reindex

/-!
# Restricting tuples to one entry

Let `B : P ⥤ Fin_*ᵒᵖ` be a diagram of finite pointed sets and let `x v` be a compatible choice of
elements at the objects `v` of a sieve `U` of `P`, such that `x w` is the only element sent to
`x v` for `v ⟶ w` in `U` (`SSet.tuple.IsEntry`). Replacing the pointed set at `v ∈ U` by `⟨1⟩`,
which stands for the element `x v`, gives a new diagram (`SSet.tuple.IsEntry.functor`). For a
diagram of tuples over `B`, the tuples at the objects of `U` can accordingly be replaced by their
entries at `x` (`SSet.tuple.entry`). This construction is compatible with restriction
(`SSet.tuple.map_entry`, `SSet.tuple.entry_comp`).

## References

* J. Lurie, *Higher Algebra*, Proposition 2.4.1.5.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace TauCeti.FinPointed

variable {m n : FinPointed.{u}}

/-- The pointed map given by a map of natural numbers. -/
def ofAct (f : ℕ → ℕ) (h₀ : f 0 = 0) (h : ∀ a < m.len + 1, f a < n.len + 1) : m ⟶ n :=
  ⟨fun a ↦ ⟨f a, h a a.isLt⟩, Fin.ext h₀⟩

lemma act_ofAct (f : ℕ → ℕ) (h₀ : f 0 = 0) (h : ∀ a < m.len + 1, f a < n.len + 1) {a : ℕ}
    (ha : a < m.len + 1) : (ofAct (m := m) (n := n) f h₀ h).act a = f a :=
  Hom.act_of_lt _ ha

lemma hom_ext_act {f g : m ⟶ n} (h : ∀ a < m.len + 1, f.act a = g.act a) : f = g :=
  hom_ext fun i ↦ Fin.ext (by simpa using h i i.isLt)

end TauCeti.FinPointed

namespace SSet.tuple

open finPointedOp

/-- Reindexing a restricted family is reindexing the family. -/
lemma reindex_comp {C K L X : SSet.{u}} {g : K ⟶ tuple C} {k : L ⟶ K} {h : X ⟶ L}
    {b : X ⟶ finPointedOp.{u}} {y : X _⦋0⦌ → ℕ → ℕ} (H : IsReindexing ((k ≫ g) ≫ proj C) h b y)
    (H' : IsReindexing (g ≫ proj C) (h ≫ k) b y) : reindex H = reindex H' := by
  have e : H.elements ≫ elements.map (g ≫ proj C) k = H'.elements :=
    elements.hom_ext rfl fun v ↦ (H.num_elements v).trans (H'.num_elements v).symm
  exact congrArg (fun f ↦ mk b (f ≫ eval g)) e

variable {P Q R : Type u} [SmallCategory P] [SmallCategory Q] [SmallCategory R]

/-- A compatible choice of elements `x v` of the pointed sets `B v`, for `v` in a sieve `U`, such
that `x w` is the only element sent to `x v` for `v ⟶ w` in `U`. -/
structure IsEntry (B : P ⥤ FinPointed.{u}ᵒᵖ) (U : P → Prop) (x : P → ℕ) : Prop where
  down {v w : P} (f : v ⟶ w) : U w → U v
  ne_zero {v : P} : U v → x v ≠ 0
  act_eq {v w : P} (f : v ⟶ w) : U w → (B.map f).unop.act (x w) = x v
  eq_of_act_eq {v w : P} (f : v ⟶ w) : U w → ∀ a < (B.obj w).unop.len + 1,
    (B.map f).unop.act a = x v → a = x w

namespace IsEntry

variable {B : P ⥤ FinPointed.{u}ᵒᵖ} {U : P → Prop} {x : P → ℕ}

lemma comp (H : IsEntry B U x) (h : R ⥤ P) :
    IsEntry (h ⋙ B) (fun v ↦ U (h.obj v)) (fun v ↦ x (h.obj v)) where
  down f := H.down (h.map f)
  ne_zero := H.ne_zero
  act_eq f := H.act_eq (h.map f)
  eq_of_act_eq f := H.eq_of_act_eq (h.map f)

open scoped Classical in
/-- The map of pointed sets underlying a map of `IsEntry.functor`. -/
noncomputable def fn (B : P ⥤ FinPointed.{u}ᵒᵖ) (U : P → Prop) (x : P → ℕ) {v w : P} (f : v ⟶ w)
    (a : ℕ) : ℕ :=
  if U w then a else if U v then (if (B.map f).unop.act a = x v then 1 else 0) else
    (B.map f).unop.act a

lemma fn_of_mem {v w : P} (f : v ⟶ w) (hw : U w) (a : ℕ) : fn B U x f a = a := by
  simp [fn, hw]

lemma fn_of_notMem {v w : P} (f : v ⟶ w) (hw : ¬ U w) (hv : ¬ U v) (a : ℕ) :
    fn B U x f a = (B.map f).unop.act a := by
  simp [fn, hw, hv]

lemma fn_of_mem_of_notMem {v w : P} (f : v ⟶ w) (hw : ¬ U w) (hv : U v) {a : ℕ}
    (ha : (B.map f).unop.act a = x v) : fn B U x f a = 1 := by
  simp [fn, hw, hv, ha]

lemma fn_eq_zero {v w : P} (f : v ⟶ w) (hw : ¬ U w) (hv : U v) {a : ℕ}
    (ha : (B.map f).unop.act a ≠ x v) : fn B U x f a = 0 := by
  simp [fn, hw, hv, ha]

open scoped Classical in
/-- The numbers of elements of the pointed sets of `IsEntry.functor`. -/
noncomputable def card (B : P ⥤ FinPointed.{u}ᵒᵖ) (U : P → Prop) (v : P) : ℕ :=
  if U v then 1 else (B.obj v).unop.len

lemma card_of_mem {v : P} (hv : U v) : card B U v = 1 := by simp [card, hv]

lemma card_of_notMem {v : P} (hv : ¬ U v) : card B U v = (B.obj v).unop.len := by
  simp [card, hv]

lemma fn_zero (H : IsEntry B U x) {v w : P} (f : v ⟶ w) : fn B U x f 0 = 0 := by
  by_cases hw : U w
  · rw [fn_of_mem f hw]
  by_cases hv : U v
  · exact fn_eq_zero f hw hv (by rw [FinPointed.Hom.act_zero]; exact (H.ne_zero hv).symm)
  · rw [fn_of_notMem f hw hv, FinPointed.Hom.act_zero]

lemma fn_lt (H : IsEntry B U x) {v w : P} (f : v ⟶ w) (a : ℕ) (ha : a < card B U w + 1) :
    fn B U x f a < card B U v + 1 := by
  by_cases hw : U w
  · rw [fn_of_mem f hw, card_of_mem (H.down f hw)]
    rwa [card_of_mem hw] at ha
  by_cases hv : U v
  · rw [card_of_mem hv]
    by_cases h : (B.map f).unop.act a = x v
    · simp [fn_of_mem_of_notMem f hw hv h]
    · simp [fn_eq_zero f hw hv h]
  · rw [fn_of_notMem f hw hv, card_of_notMem hv]
    exact FinPointed.Hom.act_lt (B.map f).unop a

lemma fn_id (v : P) (a : ℕ) (ha : a < card B U v + 1) : fn B U x (𝟙 v) a = a := by
  by_cases hv : U v
  · exact fn_of_mem _ hv a
  · rw [fn_of_notMem _ hv hv, B.map_id]
    exact FinPointed.act_id_of_lt (by rwa [card_of_notMem hv] at ha)

lemma act_comp (B : P ⥤ FinPointed.{u}ᵒᵖ) {v w t : P} (f : v ⟶ w) (g : w ⟶ t) (a : ℕ) :
    (B.map (f ≫ g)).unop.act a = (B.map f).unop.act ((B.map g).unop.act a) := by
  rw [B.map_comp, unop_comp, FinPointed.act_comp]

lemma fn_comp (H : IsEntry B U x) {v w t : P} (f : v ⟶ w) (g : w ⟶ t) (a : ℕ) :
    fn B U x (f ≫ g) a = fn B U x f (fn B U x g a) := by
  by_cases ht : U t
  · rw [fn_of_mem _ ht, fn_of_mem _ ht, fn_of_mem _ (H.down g ht)]
  by_cases hw : U w
  · rw [fn_of_mem _ hw]
    by_cases h : (B.map g).unop.act a = x w
    · rw [fn_of_mem_of_notMem _ ht hw h, fn_of_mem_of_notMem _ ht (H.down f hw)]
      rw [act_comp, h, H.act_eq f hw]
    · rw [fn_eq_zero _ ht hw h, fn_eq_zero _ ht (H.down f hw)]
      rw [act_comp]
      exact fun h' ↦ h (H.eq_of_act_eq f hw _ (FinPointed.Hom.act_lt _ _) h')
  · rw [fn_of_notMem g ht hw]
    by_cases hv : U v
    · by_cases h : (B.map f).unop.act ((B.map g).unop.act a) = x v
      · rw [fn_of_mem_of_notMem _ hw hv h, fn_of_mem_of_notMem _ ht hv (by rwa [act_comp])]
      · rw [fn_eq_zero _ hw hv h, fn_eq_zero _ ht hv (by rwa [act_comp])]
    · rw [fn_of_notMem _ hw hv, fn_of_notMem _ ht hv, act_comp]

/-- The diagram of pointed sets obtained by replacing the pointed sets in `U` by `⟨1⟩`. -/
noncomputable def functor (H : IsEntry B U x) : P ⥤ FinPointed.{u}ᵒᵖ where
  obj v := op (.mk (card B U v))
  map f := (FinPointed.ofAct (fn B U x f) (H.fn_zero f) (H.fn_lt f)).op
  map_id v := Quiver.Hom.unop_inj (FinPointed.hom_ext_act fun a ha ↦
    (FinPointed.act_ofAct (fn B U x (𝟙 v)) (H.fn_zero _) (H.fn_lt _) ha).trans
      ((fn_id v a ha).trans (FinPointed.act_id_of_lt ha).symm))
  map_comp f g := Quiver.Hom.unop_inj (FinPointed.hom_ext_act fun a ha ↦ by
    refine (FinPointed.act_ofAct (fn B U x (f ≫ g)) (H.fn_zero _) (H.fn_lt _) ha).trans ?_
    refine Eq.trans ?_ (FinPointed.act_comp _ _ a).symm
    refine (H.fn_comp f g a).trans (Eq.trans ?_ (congrArg _
      (FinPointed.act_ofAct (fn B U x g) (H.fn_zero g) (H.fn_lt g) ha).symm))
    exact (FinPointed.act_ofAct (fn B U x f) (H.fn_zero f) (H.fn_lt f) (H.fn_lt g a ha)).symm)

lemma act_functor_map (H : IsEntry B U x) {v w : P} (f : v ⟶ w) {a : ℕ}
    (ha : a < card B U w + 1) : (H.functor.map f).unop.act a = fn B U x f a :=
  FinPointed.act_ofAct (fn B U x f) (H.fn_zero f) (H.fn_lt f) ha

lemma comp_functor (H : IsEntry B U x) (h : R ⥤ P) : h ⋙ H.functor = (H.comp h).functor := rfl

lemma functor_congr (H : IsEntry B U x) {x' : P → ℕ} (H' : IsEntry B U x')
    (hx : ∀ v, U v → x v = x' v) : H.functor = H'.functor := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun v w f ↦ ?_
  refine Eq.trans (Quiver.Hom.unop_inj (FinPointed.hom_ext_act fun a ha ↦ ?_))
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (H.act_functor_map f ha).trans (Eq.trans ?_ (H'.act_functor_map f ha).symm)
  by_cases hv : U v
  · simp [fn, hv, hx v hv]
  · simp [fn, hv]

end IsEntry

section

variable {C : SSet.{u}} (h : P ⥤ Q) {B : Q ⥤ FinPointed.{u}ᵒᵖ} {U : P → Prop} {x : P → ℕ}

open scoped Classical in
/-- The map from the elements of `IsEntry.functor` to those of `B`. -/
noncomputable def entryMap (U : P → Prop) (x : P → ℕ) (v : (nerve P) _⦋0⦌) (a : ℕ) : ℕ :=
  if U (v.obj 0) then x (v.obj 0) else a

lemma edgeAct_nerveMap (B : P ⥤ FinPointed.{u}ᵒᵖ) (e : (nerve P) _⦋1⦌) (a : ℕ) :
    edgeAct ((nerveMap B).app _ e) a = (B.map (e.map (homOfLE (Fin.zero_le 1)))).unop.act a :=
  rfl

lemma isValid_nerveMap_iff (B : P ⥤ FinPointed.{u}ᵒᵖ) (v : (nerve P) _⦋0⦌) (a : ℕ) :
    IsValid ((nerveMap B).app _ v) a ↔ a < (B.obj (v.obj 0)).unop.len + 1 := by
  have h : edgeAct (finPointedOp.σ 0 ((nerveMap B).app _ v)) a =
      FinPointed.Hom.act (𝟙 (B.obj (v.obj 0)).unop) a := by
    rw [← σ_naturality_apply]
    refine (edgeAct_nerveMap B _ a).trans (congrArg (FinPointed.Hom.act · a) ?_)
    refine congrArg Quiver.Hom.unop (Eq.trans (congrArg B.map ?_) (B.map_id _))
    exact v.map_id _
  change edgeAct (finPointedOp.σ 0 _) a = a ↔ _
  rw [h]
  exact ⟨fun h ↦ h ▸ FinPointed.Hom.act_lt _ _, FinPointed.act_id_of_lt⟩

lemma isReindexing_nerveMap (H : IsEntry (h ⋙ B) U x) :
    IsReindexing (P := nerve P) (K := nerve Q) (nerveMap B) (nerveMap h) (nerveMap H.functor)
      (entryMap U x) := by
  classical
  intro e a ha h'
  let f := e.map (homOfLE (Fin.zero_le 1))
  have ha' : a < IsEntry.card (h ⋙ B) U (e.obj 1) + 1 := (isValid_nerveMap_iff H.functor _ a).1 ha
  have e₁ : edgeAct ((nerveMap H.functor).app _ e) a = IsEntry.fn (h ⋙ B) U x f a :=
    H.act_functor_map f ha'
  rw [e₁] at h' ⊢
  change ((h ⋙ B).map f).unop.act (if U (e.obj 1) then x (e.obj 1) else a) =
    (if U (e.obj 0) then x (e.obj 0) else _) ∧ (if U (e.obj 0) then x (e.obj 0) else _) ≠ 0
  by_cases hw : U (e.obj 1)
  · have hv := H.down f hw
    simp only [hw, hv, ite_true]
    exact ⟨H.act_eq f hw, H.ne_zero hv⟩
  by_cases hv : U (e.obj 0)
  · simp only [hw, hv, ite_true, ite_false]
    refine ⟨?_, H.ne_zero hv⟩
    by_contra h₀
    exact h' (IsEntry.fn_eq_zero f hw hv h₀)
  · simp only [hw, hv, ite_false]
    exact ⟨(IsEntry.fn_of_notMem f hw hv a).symm, h'⟩

variable (G : nerve Q ⟶ tuple C) (hB : G ≫ proj C = nerveMap B)

include hB in
lemma isReindexing_entry (H : IsEntry (h ⋙ B) U x) :
    IsReindexing (G ≫ proj C) (nerveMap h) (nerveMap H.functor) (entryMap U x) :=
  hB ▸ isReindexing_nerveMap h H

/-- The tuples of a diagram `G`, reindexed along `h`, with those at the objects of `U` replaced by
their entries at `x`. -/
noncomputable def entry (H : IsEntry (h ⋙ B) U x) : nerve P ⟶ tuple C :=
  reindex (isReindexing_entry h G hB H)

@[simp]
lemma entry_proj (H : IsEntry (h ⋙ B) U x) :
    entry h G hB H ≫ proj C = nerveMap H.functor :=
  reindex_proj _

/-- Restriction to one entry is compatible with restriction of the domain. -/
lemma map_entry (H : IsEntry (h ⋙ B) U x) (j : R ⥤ P) :
    nerveMap j ≫ entry h G hB H = entry (j ⋙ h) G hB (H.comp j) :=
  comp_reindex _ _ _ rfl rfl fun _ ↦ rfl

/-- Restriction to one entry is compatible with restriction of the diagram. -/
lemma entry_comp (k : Q ⥤ R) {D : R ⥤ FinPointed.{u}ᵒᵖ} (F : nerve R ⟶ tuple C)
    (hF : F ≫ proj C = nerveMap D) (hF' : (nerveMap k ≫ F) ≫ proj C = nerveMap (k ⋙ D))
    (H : IsEntry (h ⋙ k ⋙ D) U x) :
    entry h (nerveMap k ≫ F) hF' H = entry (h ⋙ k) F hF H := by
  exact reindex_comp _ _

lemma entry_congr {G' : nerve Q ⟶ tuple C} (hG : G = G') {h' : P ⥤ Q} (hh : h = h')
    {x' : P → ℕ} (hx : ∀ v, U v → x v = x' v) (H : IsEntry (h ⋙ B) U x)
    (H' : IsEntry (h' ⋙ B) U x') :
    entry h G hB H = entry h' G' (hG ▸ hB) H' := by
  subst hG hh
  refine (Category.id_comp _).symm.trans (comp_reindex _ (𝟙 _) _ rfl ?_ fun v ↦ ?_)
  · rw [H.functor_congr H' hx]
    rfl
  · funext a
    by_cases hv : U (v.obj 0)
    · simp [entryMap, hv, hx _ hv]
    · simp [entryMap, hv]

end

namespace IsEntry

variable {B : P ⥤ FinPointed.{u}ᵒᵖ} {U : P → Prop} {x : P → ℕ}

private lemma heq_op_unop {m n m' n' : FinPointed.{u}} (hm : m = m') (hn : n = n') {f : m ⟶ n}
    {g : m' ⟶ n'} (h : ∀ a < m.len + 1, f.act a = g.act a) : HEq f.op g.op := by
  subst hm hn
  rw [FinPointed.hom_ext_act h]

lemma functor_of_notMem (H : IsEntry B U x) (hU : ∀ v, ¬ U v) : H.functor = B := by
  refine CategoryTheory.Functor.hext (fun v ↦ ?_) fun v w f ↦ ?_
  · exact congrArg op (FinPointed.ext (card_of_notMem (hU v)))
  · refine heq_op_unop (FinPointed.ext (card_of_notMem (hU w)))
      (FinPointed.ext (card_of_notMem (hU v))) (g := (B.map f).unop) fun a ha ↦ ?_
    exact (H.act_functor_map f ha).trans (fn_of_notMem f (hU w) (hU v) a)

end IsEntry

section

variable {C : SSet.{u}} (G : nerve Q ⟶ tuple C) {B : Q ⥤ FinPointed.{u}ᵒᵖ}
  (hB : G ≫ proj C = nerveMap B) {U : Q → Prop} {x : Q → ℕ}

/-- Replacing no tuple does not change a diagram. -/
lemma entry_of_notMem (H : IsEntry B U x) (hU : ∀ v, ¬ U v) :
    entry (h := 𝟭 Q) G hB H = G :=
  reindex_eq_self _ rfl (by rw [hB]; exact congrArg nerveMap (H.functor_of_notMem hU))
    fun v a ↦ by simp [entryMap, hU]

end

end SSet.tuple
