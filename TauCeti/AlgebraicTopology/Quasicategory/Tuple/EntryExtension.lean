/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CoCartesianLift
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.EntryGluing
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.InertProjection

/-!
# Correspondences with values in a tuple and their entries

Let `(C, E)` be a geometric setup and let `F` be a diagram of tuples indexed by the intervals of a
finite ordinal, which is constant on the intervals which do not contain the last element. If the
diagrams obtained from `F` by restriction of the last object to its entries are chains of
correspondences, then so is `F` (`SSet.corrOperad.isSimplex_of_lastEntry`). The entries of the last
object give entries of the tuples at all intervals containing the last element
(`SSet.corrOperad.isEntryCover`), so that `F` is determined by these restrictions
(`SSet.corrOperad.ext_lastEntry`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory MonoidalCategory CartesianMonoidalCategory
  TauCeti

namespace SSet.corrOperad

open corr tuple finPointedOp

variable {n : SimplexCategory}

section

variable {B : Index.{u} n ⥤ FinPointed.{u}ᵒᵖ} (hB : IsLocal B) {k : FinPointed.{u}}
  (hk : B.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k)

/-- The intervals containing the last element. -/
abbrev containsLast (n : SimplexCategory) (I : Index.{u} n) : Prop := isLastVertex n I.top

include hk in
lemma isLastElement_succ (i : Fin k.len) : IsLastElement B (i + 1) where
  lt := by
    rw [hk]
    exact Nat.succ_lt_succ i.isLt
  ne_zero := Nat.succ_ne_zero _

include hB hk in
lemma existsUnique_lastElement {I : Index.{u} n} (hI : containsLast n I) {a : ℕ}
    (ha : a < (B.obj I).unop.len + 1) (ha₀ : a ≠ 0) :
    ∃! i : Fin k.len, lastElement B (i + 1) I = a := by
  have := hB.isIso_toTop I
  have hk' : (B.obj (interval I.top I.top le_rfl)).unop.len = k.len := by
    have h : I.top = Fin.last _ := hI
    rw [h, hk]
  have h₁ : (B.map (toTop I)).unop.act ((inv (B.map (toTop I))).unop.act a) = a := by
    rw [← FinPointed.act_comp, ← unop_comp, IsIso.hom_inv_id]
    exact FinPointed.act_id_of_lt ha
  have hlt := (FinPointed.Hom.act_lt (inv (B.map (toTop I))).unop a).trans_eq
    (congrArg (· + 1) hk')
  obtain ⟨c, hc⟩ : ∃ c, (inv (B.map (toTop I))).unop.act a = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h ↦ ha₀ (by rw [← h₁, h, FinPointed.Hom.act_zero])
  rw [hc] at hlt h₁
  refine ⟨⟨c, Nat.lt_of_succ_lt_succ hlt⟩, h₁, fun j hj ↦ Fin.ext ?_⟩
  refine Nat.succ_injective (act_injective (B.map (toTop I)) ?_ ?_ (hj.trans h₁.symm))
  · exact (Nat.succ_lt_succ j.isLt).trans_eq (congrArg (· + 1) hk'.symm)
  · exact hlt.trans_eq (congrArg (· + 1) hk'.symm)

lemma isLast_id (n : SimplexCategory) : IsLast (𝟙 n) (isLastVertex n) := isLast_isLastVertex rfl

include hB hk in
/-- The entries of the last object give all entries at the intervals containing the last
element. -/
lemma isEntryCover : IsEntryCover B (containsLast n) fun (i : Fin k.len) ↦ lastElement B (i + 1) where
  down f h := (isLast_id n).mono (leOfHom f).2 h
  isEntry i := isEntry_lastElement hB (isLast_id n) (isLastElement_succ hk i)
  existsUnique hI _ ha ha₀ := existsUnique_lastElement hB hk hI ha ha₀

end

variable {C : SSet.{u}} {F F' : shape.obj n ⟶ tuple C} {k : FinPointed.{u}}

/-- A diagram of tuples is determined by its restriction to the intervals not containing the last
element and by its restrictions to the entries of the last object. -/
lemma ext_lastEntry (hB : IsLocal (base F)) (hB' : IsLocal (base F')) (h : base F = base F')
    (hk : (base F).obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k)
    (h₀ : (avoid (containsLast n)).ι ≫ F = (avoid (containsLast n)).ι ≫ F')
    (hi : ∀ (i : Fin k.len) (ha : IsLastElement (base F) (i + 1))
      (ha' : IsLastElement (base F') (i + 1)),
      lastEntry hB (isLast_id n) ha = lastEntry hB' (isLast_id n) ha') : F = F' := by
  have e := (nerveMap_functorOfDiagram (F ≫ tuple.proj C)).symm
  have e' := (nerveMap_functorOfDiagram (F' ≫ tuple.proj C)).symm.trans (congrArg nerveMap h.symm)
  refine ext_entry (isEntryCover hB hk) e e' h₀ fun i ↦ ?_
  refine (hi i (isLastElement_succ hk i) (h ▸ isLastElement_succ hk i)).trans ?_
  exact entry_base_congr h.symm _ e' (congrArg (fun B ↦ lastElement B (i + 1)) h.symm) _ _

/-- The components of an edge of a diagram of tuples between intervals containing the last element
are the components of the corresponding edges for the entries of the last object. -/
lemma forall_component_of_lastEntry (hB : IsLocal (base F))
    (hk : (base F).obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k)
    (e : (shape.{u}.obj n) _⦋1⦌) (he : containsLast n (e.obj 1)) {p : C _⦋1⦌ → Prop}
    (hp : ∀ (i : Fin k.len) b hb, p (component
      ((lastEntry hB (isLast_id n) (isLastElement_succ hk i)).app _ e) b hb)) (a : ℕ)
    (ha : edgeAct ((tuple.proj C).app _ (F.app _ e)) a ≠ 0) : p (component (F.app _ e) a ha) := by
  classical
  obtain ⟨a', ha', hv, hc, -⟩ := exists_isValid_component_eq _ a ha
  have ha₀ : a' ≠ 0 := fun h ↦ ha' (by rw [h, edgeAct_zero])
  have hv' : a' < ((base F).obj (e.obj 1)).unop.len + 1 := by
    rw [← δ_naturality_apply, ← δ_naturality_apply] at hv
    refine (isValid_nerveMap_iff (base F) ((shape.obj n).δ 0 e) a').1 ?_
    rw [nerveMap_functorOfDiagram]
    exact hv
  obtain ⟨i, hi, -⟩ := existsUnique_lastElement hB hk he hv' ha₀
  have H := isEntry_lastElement hB (isLast_id n) (isLastElement_succ hk i)
  have hcard := IsEntry.card_of_mem (B := indexMap (𝟙 n) ⋙ base F)
    (U := fun v ↦ isLastVertex n (Index.top v)) (v := e.obj 1) he
  have h₁ : edgeAct ((tuple.proj C).app _
      ((lastEntry hB (isLast_id n) (isLastElement_succ hk i)).app _ e)) 1 ≠ 0 := by
    rw [edgeAct_lastEntry hB _ _ e (by rw [hcard]; decide),
      IsEntry.fn_of_mem (U := fun v ↦ isLastVertex n (Index.top v)) _ he]
    exact one_ne_zero
  have hy : entryMap (fun v ↦ isLastVertex n (Index.top v))
      (fun v ↦ lastElement (base F) (i + 1) ((indexMap (𝟙 n)).obj v)) ((shape.obj n).δ 0 e) 1 =
        a' := (ite_eq_left he).trans hi
  have h₂ := component_reindex (isReindexing_entry (indexMap (𝟙 n)) F
    (nerveMap_functorOfDiagram _).symm H) e (a := 1)
    ((isValid_nerveMap_iff H.functor _ 1).2 (by
      refine Nat.lt_of_lt_of_eq ?_ (congrArg (· + 1) hcard.symm)
      decide)) h₁
    fun h ↦ ha' ((congrArg (edgeAct ((tuple.proj C).app _ (F.app _ e))) hy).symm.trans h)
  rw [← hc]
  exact (congrArg p (h₂.trans (component_congr (e' := F.app _ e) (a' := a') rfl hy _))).mp
    (hp i 1 h₁)

variable {E : Set (C _⦋1⦌)} [Quasicategory C]

/-- The horizontal edge of a coordinate rectangle with the smaller upper endpoint. -/
lemma lift_comp_rect_one {m : SimplexCategory} (a b : ⦋1⦌ ⟶ m)
    (h : a.toOrderHom 1 ≤ b.toOrderHom 0) :
    lift (𝟙 _) (const (stdSimplex.const 1 1 _)) ≫ rect.{u} a b h =
      horizontal a (b.toOrderHom 0) h := by
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases v <;> rfl

/-- **Correspondences with values in a tuple.** A diagram of tuples which is constant on the
intervals not containing the last element is a chain of correspondences if its restrictions to the
entries of the last object are. -/
theorem isSimplex_of_lastEntry (hB : IsLocal (base F))
    (hk : (base F).obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k)
    {x : (tuple C) _⦋0⦌} (hx : (avoid (containsLast n)).ι ≫ F = const x)
    (hE : IsGeometricSetup C E)
    (h : ∀ i : Fin k.len, IsSimplex (tuple.edges E)
      (lastEntry hB (isLast_id n) (isLastElement_succ hk i))) :
    IsSimplex (tuple.edges E) F := by
  -- The horizontal edges between intervals not containing the last element are constant.
  have hconst (c : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (hc : c.toOrderHom 1 ≤ j)
      (hj : ¬ isLastVertex n j) :
      (Edge.mk' (yonedaEquiv (horizontal c j hc ≫ F))).IsEquivalence := by
    have e : yonedaEquiv (horizontal c j hc ≫ F) = (tuple C).σ 0 x := by
      have hs : yonedaEquiv (horizontal c j hc) ∈ (avoid (containsLast n)).obj _ := fun _ ↦ hj
      rw [yonedaEquiv_comp]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hx (op ⦋1⦌)) ⟨_, hs⟩).trans ?_
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ (tuple C).map φ.op x) (Subsingleton.elim _ _)
    rw [e]
    exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id x) (e' := Edge.mk' _)
      (Edge.id_edge x)).1 (Edge.isEquivalence_id x)
  have hproj (c : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (hc : c.toOrderHom 1 ≤ j) :
      (Edge.mk' ((tuple.proj C).app _ (yonedaEquiv (horizontal c j hc ≫ F)))).IsEquivalence := by
    rw [yonedaEquiv_comp, ← nerveMap_functorOfDiagram_app, nerve.isEquivalence_mk'_iff]
    exact hB.isIso_map _ rfl
  have hentry (i : Fin k.len) (c : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (hc : c.toOrderHom 1 ≤ j)
      (hj : ¬ isLastVertex n j) :
      horizontal c j hc ≫ lastEntry hB (isLast_id n) (isLastElement_succ hk i) =
        horizontal c j hc ≫ F := by
    rw [horizontal_comp_eq, map_lastEntry, lastEntry_of_notMem, horizontal_comp_eq c j hc F]
    · rfl
    · exact fun l hl ↦ hj ((isLast_id n).mono (i := (quad c (SimplexCategory.const ⦋1⦌ n j)
        hc).toOrderHom l) ((quad c (SimplexCategory.const ⦋1⦌ n j) hc).toOrderHom.monotone
          (Fin.le_last l)) hl)
  refine ⟨fun c j hc ↦ ?_, fun c d hcd ↦ ?_⟩
  · by_cases hj : isLastVertex n j
    · refine ⟨hproj c j hc, ?_⟩
      rw [yonedaEquiv_comp]
      refine forall_component_of_lastEntry hB hk (yonedaEquiv (horizontal c j hc)) hj fun i ↦ ?_
      have := ((h i).mem c j hc).2
      rwa [yonedaEquiv_comp] at this
    · exact (tuple.isGeometricSetup_edges hE).mem_of_isEquivalence _ (hconst c j hc hj)
  · by_cases hd₀ : isLastVertex n (d.toOrderHom 0)
    · obtain ⟨j, rfl⟩ : ∃ j, d = SimplexCategory.const ⦋1⦌ n j := by
        refine ⟨d.toOrderHom 0, SimplexCategory.Hom.ext_one_left _ _ rfl ?_⟩
        exact (le_antisymm (Fin.le_last _) (hd₀ ▸ d.toOrderHom.monotone (Fin.zero_le _))).trans
          hd₀.symm
      exact cartesian_of_const_snd F c j hcd
    have e₁ (G : shape.obj n ⟶ tuple C) : (square.edgeFst (rect c d hcd ≫ G) 1).edge =
        yonedaEquiv (horizontal c _ hcd ≫ G) := by
      rw [square.edgeFst_edge, ← Category.assoc, lift_comp_rect_one]
    have e₀ (G : shape.obj n ⟶ tuple C) : (square.edgeFst (rect c d hcd ≫ G) 0).edge =
        yonedaEquiv (horizontal c (d.toOrderHom 1)
          (hcd.trans (d.toOrderHom.monotone (Fin.zero_le _))) ≫ G) := by
      rw [square.edgeFst_edge, ← Category.assoc, lift_comp_rect_zero]
    refine (square.isPullbackSquare_iff_isEquivalence_edgeFst
      ((Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _) (e₁ F)).2 (hconst c _ hcd hd₀))).2 ?_
    refine (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _) (e₀ F)).2 ?_
    by_cases hd : isLastVertex n (d.toOrderHom 1)
    · refine isEquivalence_of_component (hproj _ _ _) ?_
      rw [yonedaEquiv_comp]
      refine forall_component_of_lastEntry hB hk (yonedaEquiv (horizontal c _ _)) hd
        (p := fun l ↦ (Edge.mk' l).IsEquivalence) fun i ↦ ?_
      have h₁ := (square.isPullbackSquare_iff_isEquivalence_edgeFst
        ((Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _)
          ((e₁ _).trans (congrArg yonedaEquiv (hentry i c _ hcd hd₀)))).2 (hconst c _ hcd hd₀))).1
            ((h i).cartesian c d hcd)
      have h₂ := (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _) (e₀ _)).1 h₁
      rw [yonedaEquiv_comp] at h₂
      exact fun b hb ↦ isEquivalence_component h₂ b hb
    · exact hconst c _ _ hd

/-- **Gluing correspondences from their entries.** Let `B` be a local diagram of pointed sets, and
let `G i` be chains of correspondences, for the elements `i` of the last pointed set, which are
constant on the intervals not containing the last element and lie over the diagrams obtained from
`B` by restriction to `i`. Then there is a chain of correspondences over `B` whose restrictions to
the entries of the last object are the `G i`. -/
theorem exists_of_lastEntry {B : Index.{u} n ⥤ FinPointed.{u}ᵒᵖ} (hB : IsLocal B)
    (hk : B.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k) {x : (tuple C) _⦋0⦌}
    (hx : (avoid (containsLast n)).ι ≫ nerveMap B = const ((tuple.proj C).app _ x))
    (hE : IsGeometricSetup C E) (G : Fin k.len → (shape.obj n ⟶ tuple C))
    (hG : ∀ i, G i ≫ tuple.proj C = nerveMap
      (isEntry_lastElement hB (isLast_id n) (isLastElement_succ hk i)).functor)
    (hG₀ : ∀ i, (avoid (containsLast n)).ι ≫ G i = const x)
    (hGs : ∀ i, IsSimplex (tuple.edges E) (G i)) :
    ∃ F : shape.obj n ⟶ tuple C, base F = B ∧ (avoid (containsLast n)).ι ≫ F = const x ∧
      IsSimplex (tuple.edges E) F ∧
        ∀ (i : Fin k.len) (hF : IsLocal (base F)) (ha : IsLastElement (base F) (i + 1)),
          lastEntry hF (isLast_id n) ha = G i := by
  obtain ⟨F, hF, hF₀, hFG⟩ := exists_eq_entry (isEntryCover hB hk) (const x)
    (hx.trans (const_comp _ _).symm) G hG hG₀
  have hb : base F = B := by
    refine corr.nerveMap_injective ?_
    rw [nerveMap_functorOfDiagram]
    exact hF
  have h (i : Fin k.len) (hF' : IsLocal (base F)) (ha : IsLastElement (base F) (i + 1)) :
      lastEntry hF' (isLast_id n) ha = G i :=
    (entry_base_congr hb _ hF (congrArg (fun B ↦ lastElement B (i + 1)) hb) _ _).trans (hFG i)
  have hB' : IsLocal (base F) := hb ▸ hB
  refine ⟨F, hb, hF₀, ?_, h⟩
  refine isSimplex_of_lastEntry hB' (by rw [hb, hk]) hF₀ hE fun i ↦ ?_
  rw [h i hB']
  exact hGs i

/-- The restriction of a diagram to the intervals not containing the last element is determined by
its face opposite to the last vertex. -/
lemma avoid_ι_comp_eq {m : SimplexCategory} {D : SSet.{u}}
    {f g : shape.obj (joinVertex.obj m) ⟶ D}
    (h : shape.map (joinVertexInl m) ≫ f = shape.map (joinVertexInl m) ≫ g) :
    (avoid (containsLast (joinVertex.obj m))).ι ≫ f =
      (avoid (containsLast (joinVertex.obj m))).ι ≫ g := by
  have key (j : Fin ((joinVertex.obj m).len + 1)) (hj : j ≠ Fin.last _) :
      (joinVertexInl m).toOrderHom ((collapse m).toOrderHom j) = j := by
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    have h₁ : (joinVertexInl m).toOrderHom j = Fin.castSucc j := joinVertexInl_apply m j
    have h₂ : (collapse m).toOrderHom ((joinVertexInl m).toOrderHom j) = j :=
      congrArg (fun φ ↦ φ.toOrderHom j) (joinVertexInl_comp_collapse m)
    exact (congrArg _ ((congrArg _ h₁.symm).trans h₂)).trans h₁
  ext d s
  have hs : (shape.map (joinVertexInl m)).app d ((shape.map (collapse m)).app d s.val) = s.val := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply ULift.ext
    apply OrderDual.ofDual.injective
    apply NonemptyInterval.toProd_injective
    have h₂ : (s.val.obj i).top ≠ Fin.last _ := s.property i
    refine Prod.ext (key _ fun h₁ ↦ h₂ (le_antisymm (Fin.le_last _) ?_)) (key _ h₂)
    exact h₁.symm.trans_le (OrderDual.ofDual (s.val.obj i).down).fst_le_snd
  change f.app d s.val = g.app d s.val
  rw [← hs]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) _

end SSet.corrOperad
