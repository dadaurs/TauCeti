/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.EntryEdge
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.EntryExtension
import Mathlib.Tactic.IntervalCases

/-!
# Entries of diagrams of finite pointed sets

A chain of correspondences of tuples has an underlying diagram of finite pointed sets indexed by
intervals, in which the inclusions of the upper endpoints are invertible, that is, a simplex of
`SSet.corr.localDiagram FinPointed`. We study the diagram obtained by restriction of the last
pointed set to one of its elements `i`. Its chain of maps of pointed sets is the original chain
followed by the inert projection `ρ i` (`SSet.corrOperad.chain_entryDiagram`).

If the last pointed set is `⟨1⟩`, which has no automorphisms, then a diagram is determined by its
chain and by its face opposite to the last vertex (`SSet.corrOperad.localDiagram_ext`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory TauCeti

namespace SSet.corrOperad

open corr tuple

variable {n m : SimplexCategory}

/-! ### Diagrams ending in `⟨1⟩` -/

private lemma len_eq_of_iso {X Y : FinPointed.{u}ᵒᵖ} (f : X ≅ Y) : X.unop.len = Y.unop.len := by
  have h : Function.Bijective (fun a : Fin (Y.unop.len + 1) ↦ f.hom.unop.toFun a) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun a ↦ f.inv.unop.toFun a, fun a ↦ ?_, fun a ↦ ?_⟩
    · have := congrArg (fun g ↦ g.unop.toFun a) f.inv_hom_id
      exact this
    · have := congrArg (fun g ↦ g.unop.toFun a) f.hom_inv_id
      exact this
  exact (Nat.succ_injective (by simpa using Fintype.card_congr (Equiv.ofBijective _ h))).symm

private lemma hom_eq_id {f : FinPointed.mk.{u} 1 ⟶ .mk 1} [IsIso f] : f = 𝟙 _ := by
  refine FinPointed.hom_ext_act fun a ha ↦ ?_
  rw [FinPointed.act_id_of_lt ha]
  have h := FinPointed.Hom.act_lt f a
  have h₀ : f.act 1 ≠ 0 := fun h' ↦ one_ne_zero (act_injective f.op (a := 1) (b := 0)
    (by decide) (by decide) (h'.trans (FinPointed.Hom.act_zero f).symm))
  change a < 2 at ha
  change _ < 2 at h
  interval_cases a
  · exact FinPointed.Hom.act_zero f
  · omega

/-- The pointed set `⟨1⟩` has no automorphisms. -/
lemma subsingleton_marking {Y : FinPointed.{u}ᵒᵖ} (hY : Y = op (.mk 1)) :
    Subsingleton (Σ X : FinPointed.{u}ᵒᵖ, Y ≅ X) := by
  subst hY
  refine ⟨fun ⟨X, f⟩ ⟨X', f'⟩ ↦ ?_⟩
  obtain rfl : X = op (.mk 1) := congrArg op (FinPointed.ext (len_eq_of_iso f).symm)
  obtain rfl : X' = op (.mk 1) := congrArg op (FinPointed.ext (len_eq_of_iso f').symm)
  refine Sigma.ext rfl (heq_of_eq (Iso.ext (Quiver.Hom.unop_inj ?_)))
  exact hom_eq_id.trans hom_eq_id.symm

private lemma edge_ext_of_obj {G G' : (localDiagram FinPointed.{u}) _⦋1⦌}
    (h : (localDiagram.chain _).app _ G = (localDiagram.chain _).app _ G')
    (h₁ : G.val.obj (interval 1 1 le_rfl) = op (.mk 1)) : G = G' := by
  refine Subtype.ext (eq_of_marking_eq (τ := (localDiagram.chain _).app _ G) G.property G'.property
    rfl h.symm (funext fun I ↦ ?_))
  obtain ⟨⟨⟨a, b⟩, hab⟩⟩ := I
  fin_cases a <;> fin_cases b
  · exact (marking_interval_self _ _ 0).trans (marking_interval_self _ _ 0).symm
  · exact (subsingleton_marking h₁).elim _ _
  · exact absurd hab (by decide)
  · exact (marking_interval_self _ _ 1).trans (marking_interval_self _ _ 1).symm

/-- A diagram of spans of finite pointed sets ending in `⟨1⟩` is determined by its chain and by its
face opposite to the last vertex. -/
theorem localDiagram_ext {G G' : (localDiagram FinPointed.{u}).obj (op (joinVertex.obj m))}
    (h : (localDiagram.chain _).app _ G = (localDiagram.chain _).app _ G')
    (h₀ : (localDiagram _).map (joinVertexInl m).op G =
      (localDiagram _).map (joinVertexInl m).op G')
    (h₁ : G.val.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op (.mk 1)) : G = G' := by
  induction m using SimplexCategory.rec with | _ m
  refine localDiagram.ext_of_edges (k := m + 1) h fun i j hij ↦ ?_
  by_cases hj : j = Fin.last _
  · subst hj
    refine edge_ext_of_obj ?_ h₁
    exact ((localDiagram.chain _).naturality_apply _ G).trans
      ((congrArg _ h).trans ((localDiagram.chain _).naturality_apply _ G').symm)
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_lt (Fin.castSucc_lt_last j)).ne
    have hf : mkOfLe i.castSucc j.castSucc hij =
        mkOfLe i j (Fin.castSucc_le_castSucc_iff.1 hij) ≫ joinVertexInl ⦋m⦌ :=
      SimplexCategory.Hom.ext_one_left _ _ (joinVertexInl_apply _ i).symm
        (joinVertexInl_apply _ j).symm
    rw [hf]
    exact congrArg ((localDiagram _).map (mkOfLe i j (Fin.castSucc_le_castSucc_iff.1 hij)).op) h₀

/-! ### Restriction to an entry -/

section

variable {B : Index.{u} n ⥤ FinPointed.{u}ᵒᵖ} (hB : IsLocal B) {k : FinPointed.{u}}
  (hk : B.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k) (i : Fin k.len)

/-- The diagram obtained by restriction of the last pointed set to one of its elements. -/
noncomputable abbrev entryDiagram : Index.{u} n ⥤ FinPointed.{u}ᵒᵖ :=
  (isEntry_lastElement hB (isLast_id n) (isLastElement_succ hk i)).functor

lemma entryDiagram_obj {I : Index.{u} n} (hI : containsLast n I) :
    (entryDiagram hB hk i).obj I = op (.mk 1) :=
  congrArg op (FinPointed.ext (IsEntry.card_of_mem (U := fun v ↦ isLastVertex n (Index.top v)) hI))

/-- The restriction does not change the diagram on the intervals not containing the last
element. -/
lemma indexMap_comp_entryDiagram (θ : m ⟶ n) (hθ : ∀ j, ¬ isLastVertex n (θ.toOrderHom j)) :
    indexMap θ ⋙ entryDiagram hB hk i = indexMap θ ⋙ B :=
  IsEntry.functor_of_notMem ((isEntry_lastElement hB (isLast_id n)
    (isLastElement_succ hk i)).comp (indexMap θ)) fun _ ↦ hθ _

lemma isLocal_entryDiagram : IsLocal (entryDiagram hB hk i) := by
  intro a b h
  by_cases hb : isLastVertex n b
  · have H := isEntry_lastElement hB (isLast_id n) (isLastElement_succ hk i)
    refine (isIso_unop_iff _).1 (isIso_of_act ?_ _ fun c hc ↦ ?_)
    · exact (IsEntry.card_of_mem (U := fun v ↦ isLastVertex n (Index.top v))
        (v := interval b b le_rfl) hb).trans
        (IsEntry.card_of_mem (U := fun v ↦ isLastVertex n (Index.top v))
          (v := interval a b h) hb).symm
    · exact (H.act_functor_map _ hc).trans
        (IsEntry.fn_of_mem (U := fun v ↦ isLastVertex n (Index.top v))
          (w := interval b b le_rfl) _ hb c)
  · have h₁ : IsLocal (indexMap (mkOfLe a b h) ⋙ entryDiagram hB hk i) := by
      rw [indexMap_comp_entryDiagram]
      · exact hB.comp_indexMap _
      · intro j hj
        refine hb (le_antisymm (Fin.le_last _) ?_)
        exact hj.symm.trans_le ((mkOfLe a b h).toOrderHom.monotone (Fin.le_last j))
    exact h₁ 0 1 (Fin.zero_le _)

end

/-- The map given by a span of pointed sets whose second leg is invertible. -/
lemma diagonal_hom_comp {G : Index.{u} ⦋1⦌ ⥤ FinPointed.{u}ᵒᵖ} (hG : IsLocal G) :
    ComposableArrows.hom (n := 1) (diagonal G hG) ≫
      (G.map (incl (Fin.zero_le 1) le_rfl (Fin.zero_le 1) le_rfl)).unop =
        (G.map (incl (Fin.zero_le 1) le_rfl le_rfl (Fin.zero_le 1))).unop := by
  have := hG 0 1 (Fin.zero_le _)
  exact congrArg Quiver.Hom.unop (IsIso.hom_inv_id_assoc
    (G.map (incl (Fin.zero_le 1) le_rfl (Fin.zero_le 1) le_rfl)) _)

private lemma act_homEquiv {x y : (nerve FinPointed.{u}) _⦋0⦌} (e : (nerve FinPointed.{u}).Edge x y)
    (a : ℕ) : (nerve.homEquiv e).act a = e.edge.hom.act a := by
  have key {X X' Y Y' : FinPointed.{u}} (h : X' = X) (h' : Y = Y') (f : X ⟶ Y) :
      (eqToHom h ≫ f ≫ eqToHom h').act a = f.act a := by
    subst h h'
    simp
  exact (congrArg (FinPointed.Hom.act · a) (nerve.homEquiv_apply e)).trans (key _ _ _)

private lemma ext_act {F F' : ComposableArrows FinPointed.{u} 1} (h₀ : F.obj 0 = F'.obj 0)
    (h₁ : F.obj 1 = F'.obj 1) (h : ∀ a < (F.obj 0).len + 1, F.hom.act a = F'.hom.act a) :
    F = F' := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective F
  obtain ⟨X', Y', f', rfl⟩ := ComposableArrows.mk₁_surjective F'
  obtain rfl : X = X' := h₀
  obtain rfl : Y = Y' := h₁
  exact congrArg ComposableArrows.mk₁ (FinPointed.hom_ext_act h)

/-- Restriction of a map of pointed sets to an entry is composition with the inert projection. -/
lemma diagonal_entryDiagram {B : Index.{u} ⦋1⦌ ⥤ FinPointed.{u}ᵒᵖ} (hB : IsLocal B)
    {k : FinPointed.{u}} (hk : B.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k)
    (i : Fin k.len) {x y z : (nerve FinPointed.{u}) _⦋0⦌} (e : (nerve FinPointed.{u}).Edge x y)
    (b : (nerve FinPointed.{u}).Edge y z) (c : (nerve FinPointed.{u}).Edge x z)
    (he : diagonal B hB = e.edge) (hb : b.edge = ComposableArrows.mk₁ (FinPointed.ρ i))
    (h : nerve.homEquiv e ≫ nerve.homEquiv b = nerve.homEquiv c) :
    diagonal (entryDiagram hB hk i) (isLocal_entryDiagram hB hk i) = c.edge := by
  have hD := isLocal_entryDiagram hB hk i
  have H := isEntry_lastElement hB (isLast_id ⦋1⦌) (isLastElement_succ hk i)
  have hn : ¬ containsLast ⦋1⦌ (interval.{u} 0 0 le_rfl) := by decide
  have hk₁ : (B.obj (interval 1 1 le_rfl)).unop.len = k.len := congrArg (·.unop.len) hk
  have h₀ : ((entryDiagram hB hk i).obj (interval 0 0 le_rfl)).unop.len =
      (B.obj (interval 0 0 le_rfl)).unop.len :=
    IsEntry.card_of_notMem (B := indexMap (𝟙 ⦋1⦌) ⋙ B)
      (U := fun v ↦ isLastVertex ⦋1⦌ (Index.top v)) hn
  refine ext_act ?_ ?_ fun a ha ↦ ?_
  · refine (FinPointed.ext h₀).trans
      ((congrArg (fun F : ComposableArrows _ 1 ↦ F.obj 0) he).trans ?_)
    exact (congrArg (fun F : ComposableArrows _ 0 ↦ F.obj 0) (e.src_eq.trans c.src_eq.symm) :)
  · refine (congrArg unop (entryDiagram_obj hB hk i rfl)).trans ?_
    refine (congrArg (fun F : ComposableArrows _ 1 ↦ F.obj 1) hb).symm.trans ?_
    exact (congrArg (fun F : ComposableArrows _ 0 ↦ F.obj 0) (b.tgt_eq.trans c.tgt_eq.symm) :)
  · have hc : c.edge.hom.act a = (FinPointed.ρ i).act (ComposableArrows.hom (n := 1)
        (diagonal B hB) |>.act a) := by
      rw [← act_homEquiv c, ← h, FinPointed.act_comp, act_homEquiv, act_homEquiv, he, hb]
      rfl
    refine Eq.trans ?_ hc.symm
    generalize hd : FinPointed.Hom.act (ComposableArrows.hom (n := 1) (diagonal B hB)) a = d
    generalize ht : FinPointed.Hom.act (ComposableArrows.hom (n := 1)
      (diagonal (entryDiagram hB hk i) hD)) a = t
    let up := incl.{u} (n := ⦋1⦌) (Fin.zero_le 1) le_rfl (Fin.zero_le 1) le_rfl
    let lo := incl.{u} (n := ⦋1⦌) (Fin.zero_le 1) le_rfl le_rfl (Fin.zero_le 1)
    have hd' : d < k.len + 1 := by
      rw [← hd, ← hk₁]
      exact FinPointed.Hom.act_lt _ _
    have ht' : t < IsEntry.card (indexMap (𝟙 ⦋1⦌) ⋙ B)
        (fun v ↦ isLastVertex ⦋1⦌ (Index.top v)) (interval 1 1 le_rfl) + 1 := by
      rw [← ht]
      exact FinPointed.Hom.act_lt _ _
    have e₁ : ((entryDiagram hB hk i).map up).unop.act t =
        ((entryDiagram hB hk i).map lo).unop.act a := by
      rw [← ht]
      exact (FinPointed.act_comp _ _ _).symm.trans
        (congrArg (FinPointed.Hom.act · a) (diagonal_hom_comp hD))
    have e₂ : (B.map up).unop.act d = (B.map lo).unop.act a := by
      rw [← hd]
      exact (FinPointed.act_comp _ _ _).symm.trans
        (congrArg (FinPointed.Hom.act · a) (diagonal_hom_comp hB))
    have e₃ : ((entryDiagram hB hk i).map up).unop.act t = t :=
      (H.act_functor_map up ht').trans (IsEntry.fn_of_mem
        (U := fun v ↦ isLastVertex ⦋1⦌ (Index.top v)) (w := interval 1 1 le_rfl) up rfl t)
    rw [e₃] at e₁
    have e₄ := H.act_functor_map lo ha
    rw [e₁, act_ρ i hd']
    refine e₄.trans ?_
    split_ifs with hdi
    · subst hdi
      exact IsEntry.fn_of_mem_of_notMem (U := fun v ↦ isLastVertex ⦋1⦌ (Index.top v))
        (v := interval 0 1 (Fin.zero_le 1)) lo hn rfl e₂.symm
    · refine IsEntry.fn_eq_zero (U := fun v ↦ isLastVertex ⦋1⦌ (Index.top v))
        (v := interval 0 1 (Fin.zero_le 1)) lo hn rfl fun h' ↦ hdi ?_
      have := hB 0 1 (Fin.zero_le 1)
      refine act_injective (B.map up) ?_ ?_ (e₂.trans h')
      · exact hd'.trans_eq (congrArg (· + 1) hk₁.symm)
      · exact (Nat.succ_lt_succ i.isLt).trans_eq (congrArg (· + 1) hk₁.symm)

/-! ### Diagrams in the mapping space of `⟨k⟩` -/

section

private lemma functor_congr_pred {P : Type u} [SmallCategory P] {B : P ⥤ FinPointed.{u}ᵒᵖ}
    {U U' : P → Prop} {x x' : P → ℕ} (H : IsEntry B U x) (H' : IsEntry B U' x') (hU : U = U')
    (hx : ∀ v, U v → x v = x' v) : H.functor = H'.functor := by
  subst hU
  exact H.functor_congr H' hx

variable {B : Index.{u} n ⥤ FinPointed.{u}ᵒᵖ} (hB : IsLocal B) {k : FinPointed.{u}}
  (hk : B.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k) (i : Fin k.len)

include hk in
lemma indexMap_comp_obj_last {θ : m ⟶ n} (hθ : θ.toOrderHom (Fin.last _) = Fin.last _) :
    (indexMap θ ⋙ B).obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k := by
  refine (congrArg B.obj ?_).trans hk
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext hθ hθ

/-- The formation of `entryDiagram` is compatible with maps under which exactly the last element
is sent to the last element. -/
lemma indexMap_comp_entryDiagram_of_last (θ : m ⟶ n)
    (hθ : ∀ j, isLastVertex n (θ.toOrderHom j) ↔ isLastVertex m j) :
    indexMap θ ⋙ entryDiagram hB hk i = entryDiagram (hB.comp_indexMap θ)
      (indexMap_comp_obj_last hk ((hθ _).2 rfl)) i := by
  refine functor_congr_pred ((isEntry_lastElement hB (isLast_id n)
    (isLastElement_succ hk i)).comp (indexMap θ)) _ (funext fun v ↦ propext (hθ _)) fun _ _ ↦ rfl

end

/-- Two simplices of a right mapping space in the nerve of a category agree if their vertices
agree. -/
private lemma eq_of_forall_vertex {D : Type u} [SmallCategory D] {x y : (nerve D) _⦋0⦌}
    {s t : ((nerve D).rightMappingSpace x y : SSet.{u}).obj (op m)}
    (h : ∀ v : ⦋0⦌ ⟶ m, ((nerve D).rightMappingSpace x y : SSet.{u}).map v.op s =
      ((nerve D).rightMappingSpace x y : SSet.{u}).map v.op t) : s = t := by
  refine yonedaEquiv.symm.injective (rightMappingSpace.hom_ext_of_isStrictSegal fun v ↦ ?_)
  rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app]
  exact h _

/-- Let `B` be a diagram of spans of pointed sets whose chain is constant with value `x`, followed
by a map `e`. Then the chain of the restriction of `B` to the entry `i` is constant with value `x`,
followed by the composition of `e` and `ρ i`. -/
theorem chain_entryDiagram {B : Index.{u} (joinVertex.obj m) ⥤ FinPointed.{u}ᵒᵖ} (hB : IsLocal B)
    {k : FinPointed.{u}} (hk : B.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k)
    (i : Fin k.len) {x y z : (nerve FinPointed.{u}) _⦋0⦌} (e : (nerve FinPointed.{u}).Edge x y)
    (b : (nerve FinPointed.{u}).Edge y z) (c : (nerve FinPointed.{u}).Edge x z)
    (he : (localDiagram.chain _).app (op (joinVertex.obj m)) ⟨B, hB⟩ =
      (nerve FinPointed.{u}).map (joinVertex.map (SimplexCategory.const m ⦋0⦌ 0)).op e.edge)
    (hb : b.edge = ComposableArrows.mk₁ (FinPointed.ρ i))
    (h : nerve.homEquiv e ≫ nerve.homEquiv b = nerve.homEquiv c) :
    (localDiagram.chain _).app (op (joinVertex.obj m))
      ⟨entryDiagram hB hk i, isLocal_entryDiagram hB hk i⟩ =
        (nerve FinPointed.{u}).map (joinVertex.map (SimplexCategory.const m ⦋0⦌ 0)).op c.edge := by
  let κ := SimplexCategory.const m ⦋0⦌ 0
  let G : (localDiagram FinPointed.{u}).obj (op (joinVertex.obj m)) :=
    ⟨entryDiagram hB hk i, isLocal_entryDiagram hB hk i⟩
  let w {a a' : (nerve FinPointed.{u}) _⦋0⦌} (f : (nerve FinPointed.{u}).Edge a a') :
      ((nerve FinPointed.{u}).rightMappingSpace a a' : SSet.{u}) _⦋0⦌ :=
    ⟨f.edge, rightMappingSpace.obj₀Equiv_symm_apply_coe f ▸
      (rightMappingSpace.obj₀Equiv.symm f).property⟩
  have hκ {a a' : (nerve FinPointed.{u}) _⦋0⦌} (f : (nerve FinPointed.{u}).Edge a a')
      (v : ⦋0⦌ ⟶ m) : (nerve FinPointed.{u}).map (joinVertex.map v).op
        ((nerve FinPointed.{u}).map (joinVertex.map κ).op f.edge) = f.edge := by
    have h₁ : (joinVertex.map κ).op ≫ (joinVertex.map v).op = 𝟙 _ := by
      rw [← op_comp, ← Functor.map_comp, Subsingleton.elim (v ≫ κ) (𝟙 _),
        CategoryTheory.Functor.map_id, op_id]
    refine (ConcreteCategory.congr_hom ((nerve FinPointed.{u}).map_comp _ _) f.edge).symm.trans ?_
    exact (congrArg (fun φ ↦ (nerve FinPointed.{u}).map φ f.edge) h₁).trans
      (ConcreteCategory.congr_hom ((nerve FinPointed.{u}).map_id _) _)
  have hG (v : ⦋0⦌ ⟶ m) : (nerve FinPointed.{u}).map (joinVertex.map v).op
      ((localDiagram.chain _).app _ G) = c.edge := by
    have hl := joinVertex_map_eq_last_iff v
    have hk' := indexMap_comp_obj_last hk (joinVertex_map_last v)
    refine ((localDiagram.chain _).naturality_apply (joinVertex.map v).op _).symm.trans ?_
    refine (congrArg ((localDiagram.chain _).app _) (Subtype.ext
      (a2 := ⟨entryDiagram (hB.comp_indexMap (joinVertex.map v)) hk' i,
        isLocal_entryDiagram _ hk' i⟩)
      (indexMap_comp_entryDiagram_of_last hB hk i (joinVertex.map v) hl))).trans ?_
    refine diagonal_entryDiagram (hB.comp_indexMap _) hk' i e b c ?_ hb h
    refine ((localDiagram.chain _).naturality_apply (joinVertex.map v).op ⟨B, hB⟩).trans ?_
    exact (congrArg _ he).trans (hκ e v)
  let t := ((nerve FinPointed.{u}).rightMappingSpace x z : SSet.{u}).map κ.op (w c)
  have hκ' {a a' : (nerve FinPointed.{u}) _⦋0⦌} (f : (nerve FinPointed.{u}).Edge a a') :
      (nerve FinPointed.{u}).map (joinVertexInl m).op
        ((nerve FinPointed.{u}).map (joinVertex.map κ).op f.edge) =
        (nerve FinPointed.{u}).map κ.op a :=
    ((mem_rightMappingSpace_obj_iff _).1
      (((nerve FinPointed.{u}).rightMappingSpace a a' : SSet.{u}).map κ.op (w f)).property).1
  let v₀ : ⦋0⦌ ⟶ m := SimplexCategory.const ⦋0⦌ m 0
  have hmem : (localDiagram.chain _).app _ G ∈
      ((nerve FinPointed.{u}).rightMappingSpace x z).obj (op m) := by
    refine (mem_rightMappingSpace_obj_iff _).2 ⟨?_, ?_⟩
    · refine Eq.trans ?_ (hκ' e)
      rw [← he]
      refine ((localDiagram.chain _).naturality_apply (joinVertexInl m).op _).symm.trans ?_
      refine Eq.trans ?_ ((localDiagram.chain _).naturality_apply (joinVertexInl m).op _)
      refine congrArg ((localDiagram.chain _).app _) (Subtype.ext
        (indexMap_comp_entryDiagram hB hk i (joinVertexInl m) fun j hj ↦ ?_))
      exact Fin.castSucc_ne_last j ((joinVertexInl_apply m j).symm.trans hj)
    · rw [← joinVertexInr_comp_joinVertex_map v₀]
      refine (ConcreteCategory.congr_hom ((nerve FinPointed.{u}).map_comp (joinVertex.map v₀).op
        (joinVertexInr ⦋0⦌).op) _).trans ?_
      refine (congrArg ((nerve FinPointed.{u}).map (joinVertexInr ⦋0⦌).op) (hG v₀)).trans ?_
      exact ((mem_rightMappingSpace_obj_iff (m := ⦋0⦌) _).1 (w c).property).2
  refine congrArg Subtype.val (eq_of_forall_vertex (s := ⟨_, hmem⟩) (t := t) fun v ↦ ?_)
  exact Subtype.ext ((hG v).trans (hκ c v).symm)

end SSet.corrOperad
