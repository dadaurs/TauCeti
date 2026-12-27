/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.LastEntry

/-!
# Restricting the last object of a chain to one entry gives correspondences

Let `(C, E)` be a geometric setup. We show that the construction `SSet.corrOperad.lastEntry`, which
replaces the last objects of a chain of correspondences of tuples by one of their entries, gives
again a simplex of `Corr(C, E)^⊗` (`SSet.corrOperad.isSimplex_lastEntry`).

A coordinate rectangle in which all or none of the tuples with the larger upper endpoint are
replaced is a pullback square, since either it is a rectangle of the original diagram or its
vertical edges have equivalences as components. The other rectangles are obtained from these two
kinds by pasting.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory TauCeti

namespace SSet

namespace tuple

open finPointedOp

variable {C K P : SSet.{u}} {g : K ⟶ tuple C} {h : P ⟶ K} {b' : P ⟶ finPointedOp.{u}}
  {y : P _⦋0⦌ → ℕ → ℕ}

/-- The components of a reindexed map of tuples are components of the original map. -/
lemma forall_component_reindex (H : IsReindexing (g ≫ proj C) h b' y) (e : P _⦋1⦌)
    {p : C _⦋1⦌ → Prop} (hp : ∀ a ha, p (component (g.app _ (h.app _ e)) a ha)) (a : ℕ)
    (ha : edgeAct ((proj C).app _ ((reindex H).app _ e)) a ≠ 0) :
    p (component ((reindex H).app _ e) a ha) := by
  obtain ⟨a', ha', hv, he, -⟩ := exists_isValid_component_eq _ a ha
  have hb {n} (t : P _⦋n⦌) : (proj C).app _ ((reindex H).app _ t) = b'.app _ t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (reindex_proj H) (op ⦋n⦌)) t
  have hv' : IsValid (b'.app _ (P.δ 0 e)) a' := by
    rwa [hb, ← δ_naturality_apply] at hv
  have h₂ := H e a' hv' (by rwa [← hb])
  rw [← he, component_reindex H e hv' ha' fun h₀ ↦ h₂.2 (h₂.1.symm.trans h₀)]
  exact hp _ _

end tuple

namespace corrOperad

open corr tuple finPointedOp

variable {n m l : SimplexCategory}

private lemma isIso_of_act {X Y : FinPointed.{u}} (h : X.len = Y.len) (f : X ⟶ Y)
    (hf : ∀ a < X.len + 1, f.act a = a) : IsIso f := by
  obtain rfl : X = Y := FinPointed.ext h
  rw [FinPointed.hom_ext_act (g := 𝟙 X)
    fun a ha ↦ (hf a ha).trans (FinPointed.act_id_of_lt ha).symm]
  infer_instance

private lemma rect_ext {Q : Type u} [Preorder Q] (v w : Δ[1] ⊗ Δ[1] ⟶ nerve Q)
    (h : ∀ x y : Fin 2, nerveEquiv (v.app _
      (stdSimplex.obj₀Equiv.symm x, stdSimplex.obj₀Equiv.symm y)) =
      nerveEquiv (w.app _ (stdSimplex.obj₀Equiv.symm x, stdSimplex.obj₀Equiv.symm y))) :
    v = w := by
  refine nerve.hom_ext_of_preorder fun ⟨x, y⟩ ↦ ?_
  obtain ⟨x, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨y, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  exact h x y

/-- The monotone map given by the four endpoints of a coordinate rectangle. -/
def quad (a b : ⦋1⦌ ⟶ m) (h : a.toOrderHom 1 ≤ b.toOrderHom 0) : ⦋3⦌ ⟶ m :=
  SimplexCategory.Hom.mk
    { toFun := ![a.toOrderHom 0, a.toOrderHom 1, b.toOrderHom 0, b.toOrderHom 1]
      monotone' := by
        refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
        fin_cases i
        · exact a.toOrderHom.monotone (Fin.zero_le _)
        · exact h
        · exact b.toOrderHom.monotone (Fin.zero_le _) }

/-- Every coordinate rectangle is the restriction of the standard one. -/
lemma rect_comp_eq {D : SSet.{u}} (a b : ⦋1⦌ ⟶ m) (h : a.toOrderHom 1 ≤ b.toOrderHom 0)
    (F : shape.obj m ⟶ D) :
    rect a b h ≫ F = rect (n := ⦋3⦌) (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide) ≫
        shape.map (quad a b h) ≫ F := by
  refine Eq.trans (congrArg (· ≫ F) ?_) (Category.assoc _ _ F)
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨v₁, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₁
  obtain ⟨v₂, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₂
  fin_cases v₁ <;> fin_cases v₂ <;> rfl

/-- The horizontal edge of a coordinate rectangle with the larger upper endpoint. -/
lemma lift_comp_rect_zero (a b : ⦋1⦌ ⟶ m) (h : a.toOrderHom 1 ≤ b.toOrderHom 0) :
    lift (𝟙 _) (const (stdSimplex.const 1 0 _)) ≫ rect.{u} a b h =
      horizontal a (b.toOrderHom 1) (h.trans (b.toOrderHom.monotone (Fin.zero_le _))) := by
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases v <;> rfl

/-- Every coordinate edge is the restriction of the standard one. -/
lemma horizontal_comp_eq {D : SSet.{u}} (a : ⦋1⦌ ⟶ m) (j : Fin (m.len + 1))
    (h : a.toOrderHom 1 ≤ j) (F : shape.obj m ⟶ D) :
    horizontal a j h ≫ F =
      horizontal (n := ⦋3⦌) (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) (2 : Fin 4)
        (by decide) ≫ shape.map (quad a (SimplexCategory.const ⦋1⦌ m j) h) ≫ F := by
  refine Eq.trans (congrArg (· ≫ F) ?_) (Category.assoc _ _ F)
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases v <;> rfl

variable {C : SSet.{u}} {s : shape.obj n ⟶ tuple C} {θ : m ⟶ n} {S : Fin (m.len + 1) → Prop}
  {a : ℕ} (hB : IsLocal (base s)) (H : IsLast θ S) (ha : IsLastElement (base s) a)

private lemma app_app_of_comp_eq {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (h : f ≫ g = k) {d : SimplexCategoryᵒᵖ} (x : X.obj d) : g.app d (f.app d x) = k.app d x := by
  subst h
  rfl

lemma lastEntry_proj_app {k : ℕ} (e : (shape.{u}.obj m) _⦋k⦌) :
    (tuple.proj C).app _ ((lastEntry hB H ha).app _ e) =
      (show shape.obj m ⟶ nerve FinPointed.{u}ᵒᵖ from
        nerveMap (isEntry_lastElement hB H ha).functor).app _ e :=
  app_app_of_comp_eq (lastEntry_proj hB H ha) e

lemma edgeAct_lastEntry (e : (shape.{u}.obj m) _⦋1⦌) {b : ℕ}
    (hb : b < IsEntry.card (indexMap θ ⋙ base s) (fun v ↦ S (Index.top v)) (e.obj 1) + 1) :
    edgeAct ((tuple.proj C).app _ ((lastEntry hB H ha).app _ e)) b =
      IsEntry.fn (indexMap θ ⋙ base s) (fun v ↦ S (Index.top v))
        (fun v ↦ lastElement (base s) a ((indexMap θ).obj v))
        (e.map (homOfLE (Fin.zero_le 1))) b := by
  rw [lastEntry_proj_app]
  exact (isEntry_lastElement hB H ha).act_functor_map _ hb

lemma isValid_lastEntry_iff (v : (shape.{u}.obj m) _⦋0⦌) (b : ℕ) :
    IsValid ((tuple.proj C).app _ ((lastEntry hB H ha).app _ v)) b ↔
      b < IsEntry.card (indexMap θ ⋙ base s) (fun v ↦ S (Index.top v)) (v.obj 0) + 1 := by
  rw [lastEntry_proj_app]
  exact isValid_nerveMap_iff (isEntry_lastElement hB H ha).functor v b

/-- The components of an edge of `lastEntry` are components of an edge of the original diagram. -/
lemma forall_component_lastEntry (e : (shape.{u}.obj m) _⦋1⦌) {p : C _⦋1⦌ → Prop}
    (hp : ∀ a ha, p (component (s.app _ ((shape.map θ).app _ e)) a ha)) (b : ℕ)
    (hb : edgeAct ((tuple.proj C).app _ ((lastEntry hB H ha).app _ e)) b ≠ 0) :
    p (component ((lastEntry hB H ha).app _ e) b hb) :=
  forall_component_reindex (isReindexing_entry (indexMap θ) s
    (nerveMap_functorOfDiagram _).symm (isEntry_lastElement hB H ha)) e hp b hb

/-- An edge between replaced tuples lies over an identity. -/
lemma isEquivalence_proj_lastEntry (e : (shape.{u}.obj m) _⦋1⦌)
    (he : S (Index.top (e.obj 1))) :
    (Edge.mk' ((tuple.proj C).app _ ((lastEntry hB H ha).app _ e))).IsEquivalence := by
  rw [lastEntry_proj_app, nerve.isEquivalence_mk'_iff]
  have he₀ : S (Index.top (e.obj 0)) := H.mono (leOfHom (e.map (homOfLE (Fin.zero_le 1)))).2 he
  have := isIso_of_act (f := ((isEntry_lastElement hB H ha).functor.map
      (e.map (homOfLE (Fin.zero_le 1)))).unop)
    ((IsEntry.card_of_mem (U := fun v ↦ S (Index.top v)) he).trans
      (IsEntry.card_of_mem (U := fun v ↦ S (Index.top v)) he₀).symm)
    fun b hb ↦ ((isEntry_lastElement hB H ha).act_functor_map _ hb).trans
      (IsEntry.fn_of_mem (U := fun v ↦ S (Index.top v)) _ he b)
  exact (isIso_unop_iff _).1 this

section

variable {E : Set (C _⦋1⦌)} (hs : IsSimplex (tuple.edges E) s)

include hs in
lemma isSimplex_lastEntry_of_notMem (hS : ∀ j, ¬ S j) :
    IsSimplex (tuple.edges E) (lastEntry hB H ha) := by
  rw [lastEntry_of_notMem hB H ha hS]
  exact hs.precomp θ

include hs in
lemma horizontal_lastEntry_mem (c : ⦋1⦌ ⟶ m) (j : Fin (m.len + 1)) (h : c.toOrderHom 1 ≤ j) :
    yonedaEquiv (horizontal c j h ≫ lastEntry hB H ha) ∈ tuple.edges E := by
  by_cases hj : S j
  · rw [yonedaEquiv_comp]
    refine ⟨isEquivalence_proj_lastEntry hB H ha _ hj, forall_component_lastEntry hB H ha _ ?_⟩
    have := (hs.mem (c ≫ θ) (θ.toOrderHom j) (θ.toOrderHom.monotone h)).2
    rwa [yonedaEquiv_comp] at this
  · have hS : ∀ i, ¬ (S ∘ (quad c (SimplexCategory.const ⦋1⦌ m j) h).toOrderHom) i :=
      fun i hi ↦ hj (H.mono (i := (quad c (SimplexCategory.const ⦋1⦌ m j) h).toOrderHom i)
        ((quad c (SimplexCategory.const ⦋1⦌ m j) h).toOrderHom.monotone (Fin.le_last i)) hi)
    rw [horizontal_comp_eq, map_lastEntry]
    exact (isSimplex_lastEntry_of_notMem hB (H.comp _) ha hs hS).mem _ _ _

/-- An edge between intervals whose upper endpoints are sent to the last element, starting at a
replaced tuple, sends distinct entries to distinct entries. -/
lemma lastEntry_injective (e : (shape.{u}.obj m) _⦋1⦌) (he : S (Index.top (e.obj 0)))
    (he' : θ.toOrderHom (Index.top (e.obj 1)) = Fin.last n.len) {b c : ℕ}
    (hb : IsValid ((tuple.proj C).app _
      ((lastEntry hB H ha).app _ ((shape.obj m).δ 0 e))) b)
    (hc : IsValid ((tuple.proj C).app _
      ((lastEntry hB H ha).app _ ((shape.obj m).δ 0 e))) c)
    (h : edgeAct ((tuple.proj C).app _ ((lastEntry hB H ha).app _ e)) b =
      edgeAct ((tuple.proj C).app _ ((lastEntry hB H ha).app _ e)) c)
    (h₀ : edgeAct ((tuple.proj C).app _ ((lastEntry hB H ha).app _ e)) b ≠ 0) : b = c := by
  have hb' := (isValid_lastEntry_iff hB H ha _ b).1 hb
  have hc' := (isValid_lastEntry_iff hB H ha _ c).1 hc
  rw [edgeAct_lastEntry hB H ha e hb'] at h h₀
  rw [edgeAct_lastEntry hB H ha e hc'] at h
  by_cases h₁ : S (Index.top (e.obj 1))
  · have hf (d : ℕ) := IsEntry.fn_of_mem (B := indexMap θ ⋙ base s) (U := fun v ↦ S (Index.top v))
      (x := fun v ↦ lastElement (base s) a ((indexMap θ).obj v))
      (e.map (homOfLE (Fin.zero_le 1))) h₁ d
    exact (hf b).symm.trans (h.trans (hf c))
  have hx {d : ℕ} (hd : IsEntry.fn (indexMap θ ⋙ base s) (fun v ↦ S (Index.top v))
      (fun v ↦ lastElement (base s) a ((indexMap θ).obj v))
        (e.map (homOfLE (Fin.zero_le 1))) d ≠ 0) :
      ((indexMap θ ⋙ base s).map (e.map (homOfLE (Fin.zero_le 1)))).unop.act d =
        lastElement (base s) a ((indexMap θ).obj (e.obj 0)) := by
    by_contra h'
    exact hd (IsEntry.fn_eq_zero (U := fun v ↦ S (Index.top v)) _ h₁ he h')
  have := hB.isIso_map ((indexMap θ).map (e.map (homOfLE (Fin.zero_le 1))))
    ((H.eq_last he).trans he'.symm)
  have hcard := IsEntry.card_of_notMem (B := indexMap θ ⋙ base s)
    (U := fun v ↦ S (Index.top v)) h₁
  exact act_injective ((base s).map ((indexMap θ).map (e.map (homOfLE (Fin.zero_le 1)))))
    (hb'.trans_eq (congrArg (· + 1) hcard)) (hc'.trans_eq (congrArg (· + 1) hcard))
    ((hx h₀).trans (hx (h ▸ h₀)).symm)

/-- An edge between intervals whose upper endpoints are sent to the last element, starting at a
replaced tuple, is surjective on entries. -/
lemma lastEntry_surjective (e : (shape.{u}.obj m) _⦋1⦌) (he : S (Index.top (e.obj 0)))
    (he' : θ.toOrderHom (Index.top (e.obj 1)) = Fin.last n.len) {b : ℕ}
    (hb : IsValid ((tuple.proj C).app _
      ((lastEntry hB H ha).app _ ((shape.obj m).δ 1 e))) b) (hb₀ : b ≠ 0) :
    ∃ c, edgeAct ((tuple.proj C).app _ ((lastEntry hB H ha).app _ e)) c = b := by
  have hb' := (isValid_lastEntry_iff hB H ha _ b).1 hb
  have hcard := IsEntry.card_of_mem (B := indexMap θ ⋙ base s)
    (U := fun v ↦ S (Index.top v)) (v := e.obj 0) he
  obtain rfl : b = 1 := by
    have : b < 1 + 1 := hb'.trans_eq (congrArg (· + 1) hcard)
    omega
  by_cases h₁ : S (Index.top (e.obj 1))
  · have hcard₁ := IsEntry.card_of_mem (B := indexMap θ ⋙ base s)
      (U := fun v ↦ S (Index.top v)) (v := e.obj 1) h₁
    exact ⟨1, (edgeAct_lastEntry hB H ha e (by rw [hcard₁]; decide)).trans
      (IsEntry.fn_of_mem (U := fun v ↦ S (Index.top v)) _ h₁ 1)⟩
  · have hcard₁ := IsEntry.card_of_notMem (B := indexMap θ ⋙ base s)
      (U := fun v ↦ S (Index.top v)) (v := e.obj 1) h₁
    refine ⟨lastElement (base s) a ((indexMap θ).obj (e.obj 1)), ?_⟩
    refine (edgeAct_lastEntry hB H ha e ?_).trans ?_
    · rw [hcard₁]
      exact FinPointed.Hom.act_lt _ _
    · refine IsEntry.fn_of_mem_of_notMem (U := fun v ↦ S (Index.top v)) _ h₁ he ?_
      exact act_lastElement ((indexMap θ).map (e.map (homOfLE (Fin.zero_le 1))))
        ((H.eq_last he).trans he'.symm) a

/-- An edge with constant lower endpoint between intervals whose upper endpoints are sent to the
last element has equivalences as components. -/
lemma isEquivalence_component_lastEntry (e : (shape.{u}.obj m) _⦋1⦌)
    (he : (indexMap θ).obj (e.obj 0) = (indexMap θ).obj (e.obj 1)) (b : ℕ)
    (hb : edgeAct ((tuple.proj C).app _ ((lastEntry hB H ha).app _ e)) b ≠ 0) :
    (Edge.mk' (component ((lastEntry hB H ha).app _ e) b hb)).IsEquivalence := by
  refine forall_component_lastEntry hB H ha e (p := fun k ↦ (Edge.mk' k).IsEquivalence) ?_ b hb
  have h : (shape.map θ).app _ e =
      (shape.obj n).σ 0 ((shape.obj n).δ 1 ((shape.map θ).app _ e)) := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    · rfl
    · exact he.symm
  rw [h, σ_naturality_apply]
  exact isEquivalence_component_σ _

variable [Quasicategory C]

include hs in
/-- A coordinate rectangle in which the tuples with the larger upper endpoint are replaced, and
whose upper endpoints are sent to the last element. -/
lemma isPullbackSquare_lastEntry (hE : IsGeometricSetup C E) (c d : ⦋1⦌ ⟶ m)
    (h : c.toOrderHom 1 ≤ d.toOrderHom 0) (hd : S (d.toOrderHom 1))
    (hd₀ : θ.toOrderHom (d.toOrderHom 0) = Fin.last n.len) :
    IsPullbackSquare (rect c d h ≫ lastEntry hB H ha) := by
  let e (i : Fin 2) : (shape.{u}.obj m) _⦋1⦌ :=
    yonedaEquiv (lift (const (stdSimplex.const 1 i _)) (𝟙 _) ≫ rect c d h)
  have hv (i : Fin 2) : (square.edgeSnd (rect c d h ≫ lastEntry hB H ha) i).edge =
      (lastEntry hB H ha).app _ (e i) := by
    rw [square.edgeSnd_edge, ← yonedaEquiv_comp, Category.assoc]
  have hv₀ : square.vertex (rect c d h ≫ lastEntry hB H ha) 1 0 =
      (lastEntry hB H ha).app _ ((shape.obj m).δ 1 (e 1)) := by
    rw [← (square.edgeSnd _ 1).src_eq, hv, δ_naturality_apply]
  have hv₁ : square.vertex (rect c d h ≫ lastEntry hB H ha) 1 1 =
      (lastEntry hB H ha).app _ ((shape.obj m).δ 0 (e 1)) := by
    rw [← (square.edgeSnd _ 1).tgt_eq, hv, δ_naturality_apply]
  have ht₀ : S (Index.top ((e 1).obj 0)) := hd
  have ht₁ : θ.toOrderHom (Index.top ((e 1).obj 1)) = Fin.last n.len := hd₀
  have he (i : Fin 2) : (indexMap θ).obj ((e i).obj 0) = (indexMap θ).obj ((e i).obj 1) := by
    apply ULift.ext
    apply OrderDual.ofDual.injective
    apply NonemptyInterval.toProd_injective
    exact Prod.ext rfl ((H.eq_last hd).trans hd₀.symm)
  have hc (i : Fin 2) (b : ℕ) (hb) : (Edge.mk' (component
      (square.edgeSnd (rect c d h ≫ lastEntry hB H ha) i).edge b hb)).IsEquivalence := by
    generalize hk : (square.edgeSnd (rect c d h ≫ lastEntry hB H ha) i).edge = k at hb
    obtain rfl := hk.symm.trans (hv i)
    exact isEquivalence_component_lastEntry hB H ha (e i) (he i) b hb
  refine isPullbackSquare_of_component hE ?_ ?_ ?_ ?_ (hc 1) (hc 0)
  · rw [square.edgeFst_edge]
    exact horizontal_lastEntry_mem hB H ha hs c _ h
  · have : (square.edgeFst (rect c d h ≫ lastEntry hB H ha) 0).edge ∈ tuple.edges E := by
      rw [square.edgeFst_edge, ← Category.assoc, lift_comp_rect_zero]
      exact horizontal_lastEntry_mem hB H ha hs c _ _
    exact this.1
  · rw [hv, hv₁]
    exact fun w w' hw hw' ↦ lastEntry_injective hB H ha (e 1) ht₀ ht₁ hw hw'
  · rw [hv, hv₀]
    exact fun w hw hw₀ ↦ lastEntry_surjective hB H ha (e 1) ht₀ ht₁ hw hw₀

include hs in
/-- **Restriction of the last object to one entry.** Replacing the last tuples of a chain of
correspondences by one of their entries gives a chain of correspondences. -/
theorem isSimplex_lastEntry (hE : IsGeometricSetup C E) :
    IsSimplex (tuple.edges E) (lastEntry hB H ha) where
  mem := horizontal_lastEntry_mem hB H ha hs
  cartesian c d h := by
    by_cases hd : S (d.toOrderHom 1)
    swap
    · -- None of the tuples is replaced.
      have hS : ∀ i, ¬ (S ∘ (quad c d h).toOrderHom) i := fun i hi ↦
        hd (H.mono ((quad c d h).toOrderHom.monotone (Fin.le_last i)) hi)
      rw [rect_comp_eq, map_lastEntry]
      exact (isSimplex_lastEntry_of_notMem hB (H.comp _) ha hs hS).cartesian _ _ _
    by_cases hd₀ : θ.toOrderHom (d.toOrderHom 0) = Fin.last n.len
    · exact isPullbackSquare_lastEntry hB H ha hs hE c d h hd hd₀
    -- We insert an interval with upper endpoint the last element which is not replaced.
    let ψ : ⦋4⦌ ⟶ n := SimplexCategory.Hom.mk
      { toFun := ![θ.toOrderHom (c.toOrderHom 0), θ.toOrderHom (c.toOrderHom 1),
          θ.toOrderHom (d.toOrderHom 0), Fin.last _, Fin.last _]
        monotone' := by
          refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
          fin_cases i
          · exact θ.toOrderHom.monotone (c.toOrderHom.monotone (Fin.zero_le _))
          · exact θ.toOrderHom.monotone h
          · exact Fin.le_last _
          · exact le_rfl }
    let T : Fin 5 → Prop := fun i ↦ i = 4
    have HT : IsLast ψ T :=
      ⟨fun {i j} hij hi ↦ le_antisymm (Fin.le_last j) (hi ▸ hij), fun {j} hj ↦ by
        obtain rfl : j = 4 := hj
        rfl⟩
    have h₁ : quad c d h ≫ θ = SimplexCategory.δ 3 ≫ ψ := by
      ext i : 3
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact H.eq_last hd
    have h₂ : S ∘ (quad c d h).toOrderHom = T ∘ (SimplexCategory.δ (n := 3) 3).toOrderHom := by
      have hn : ¬ S (d.toOrderHom 0) := fun h' ↦ hd₀ (H.eq_last h')
      have hn' : ¬ S (c.toOrderHom 1) := fun h' ↦ hn (H.mono h h')
      have hn'' : ¬ S (c.toOrderHom 0) := fun h' ↦
        hn' (H.mono (c.toOrderHom.monotone (Fin.zero_le _)) h')
      funext i
      fin_cases i
      · exact propext ⟨fun h' ↦ absurd h' hn'', fun h' ↦ absurd h' (by decide)⟩
      · exact propext ⟨fun h' ↦ absurd h' hn', fun h' ↦ absurd h' (by decide)⟩
      · exact propext ⟨fun h' ↦ absurd h' hn, fun h' ↦ absurd h' (by decide)⟩
      · exact propext ⟨fun _ ↦ rfl, fun _ ↦ hd⟩
    rw [rect_comp_eq, map_lastEntry, lastEntry_congr hB h₁ h₂,
      ← map_lastEntry hB HT ha (SimplexCategory.δ 3)]
    have e₁ : rect.{u} (n := ⦋3⦌) (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide) ≫
          shape.map (SimplexCategory.δ 3) =
        properIntervals.box (α := Fin 5) (i := 0) (k := 1) (j := 2) (l := 4)
          (by decide) (by decide) (by decide) := rect_ext _ _ fun x y ↦ by
      fin_cases x <;> fin_cases y <;> rfl
    have e₂ : rect.{u} (n := ⦋4⦌) (SimplexCategory.mkOfLe (n := 4) 0 1 (by decide))
        (SimplexCategory.mkOfLe (n := 4) 3 4 (by decide)) (by decide) =
        properIntervals.box (α := Fin 5) (i := 0) (k := 1) (j := 3) (l := 4)
          (by decide) (by decide) (by decide) := rect_ext _ _ fun x y ↦ by
      fin_cases x <;> fin_cases y <;> rfl
    have e₃ : rect.{u} (n := ⦋3⦌) (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide) ≫
          shape.map (SimplexCategory.δ 4) =
        properIntervals.box (α := Fin 5) (i := 0) (k := 1) (j := 2) (l := 3)
          (by decide) (by decide) (by decide) := rect_ext _ _ fun x y ↦ by
      fin_cases x <;> fin_cases y <;> rfl
    have p₂ := isPullbackSquare_lastEntry hB HT ha hs hE
      (SimplexCategory.mkOfLe (n := 4) 0 1 (by decide))
      (SimplexCategory.mkOfLe (n := 4) 3 4 (by decide)) (by decide) rfl rfl
    have hS : ∀ i, ¬ (T ∘ (SimplexCategory.δ (n := 3) 4).toOrderHom) i := fun i ↦ by
      fin_cases i <;> decide
    have p₃ := (isSimplex_lastEntry_of_notMem hB (HT.comp (SimplexCategory.δ 4)) ha hs hS).cartesian
      (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide)
    rw [← map_lastEntry hB HT ha (SimplexCategory.δ 4)] at p₃
    rw [← Category.assoc, e₁]
    rw [← Category.assoc, e₃] at p₃
    rw [e₂] at p₂
    exact properIntervals.paste_column (α := Fin 5) (i := 0) (k := 1) (m := 2) (j := 3) (l := 4) _
      (by decide) (by decide) (by decide) (by decide) p₂ p₃

end

end corrOperad

end SSet
