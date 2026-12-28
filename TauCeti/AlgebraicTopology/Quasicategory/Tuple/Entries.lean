/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.GeometricSetup
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.IsBaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Diagonal
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.InertProjection
import TauCeti.AlgebraicTopology.Quasicategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Cartesian
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Factorization
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.PullbackCriterion
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.EntryEdge
import Mathlib.Tactic.IntervalCases
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Single

/-!
# The entries of a tuple

The entries of a tuple `a = (x_1, …, x_n)` of objects of `C` come with inclusions `x_i ⟶ a` over the
inert projections `ρ i`, whose components are equivalences (`SSet.tuple.Entries`). Every tuple has
such a family of entries (`SSet.tuple.exists_entries`).

Let `f : b ⟶ a` be a map of tuples over an isomorphism of finite pointed sets whose components
belong to a geometric setup. The base change of `f` along the inclusion of an entry of `a` is a
component of `f`, together with the inclusion of the corresponding entry of `b`
(`SSet.tuple.Entries.exists_isPullbackSquare`).

## References

* J. Lurie, *Higher Algebra*, Notation 2.0.0.2 and Construction 2.4.3.1.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TauCeti

namespace SSet.tuple

open finPointedOp

variable {C : SSet.{u}}

/-- A tuple is indexed by one of the pointed sets `⟨n⟩`. -/
lemma exists_proj_app_eq (a : (tuple C) _⦋0⦌) :
    ∃ n : FinPointed.{u}, (proj C).app _ a = nerveEquiv.symm (op n) :=
  ⟨(nerveEquiv ((proj C).app _ a)).unop, (nerveEquiv.symm_apply_apply _).symm⟩

/-- The map of pointed sets underlying a map of tuples. -/
lemma exists_proj_app_edge_eq {a b : (tuple C) _⦋0⦌} (q : (tuple C).Edge a b)
    {m n : FinPointed.{u}} (ha : (proj C).app _ a = nerveEquiv.symm (op m))
    (hb : (proj C).app _ b = nerveEquiv.symm (op n)) :
    ∃ α : n ⟶ m, (proj C).app _ q.edge = (nerve.edgeMk α.op).edge := by
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective ((q.map (proj C)).ofEq ha hb)
  exact ⟨f.unop, (congrArg Edge.edge hf).symm⟩

lemma edgeAct_edgeMk {m n : FinPointed.{u}} (α : n ⟶ m) (a : ℕ) :
    edgeAct (nerve.edgeMk α.op).edge a = α.act a := rfl

/-- The map of pointed sets underlying a composite of maps of tuples. -/
lemma proj_app_edge_of_compStruct {x y z : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y}
    {g : (tuple C).Edge y z} {h : (tuple C).Edge x z} (c : Edge.CompStruct f g h)
    {l m n : FinPointed.{u}} {α : m ⟶ l} {β : n ⟶ m}
    (hf : (proj C).app _ f.edge = (nerve.edgeMk α.op).edge)
    (hg : (proj C).app _ g.edge = (nerve.edgeMk β.op).edge) :
    (proj C).app _ h.edge = (nerve.edgeMk (β ≫ α).op).edge := by
  obtain ⟨κ, hκ⟩ := exists_proj_app_edge_eq h (m := l) (n := n)
    (by rw [← f.src_eq, δ_naturality_apply, hf]; exact (nerve.edgeMk _).src_eq)
    (by rw [← g.tgt_eq, δ_naturality_apply, hg]; exact (nerve.edgeMk _).tgt_eq)
  rw [hκ, show κ = β ≫ α from FinPointed.hom_ext_act fun a _ ↦ ?_]
  have := edgeAct_edgeAct (c.map (proj C)) a
  simp only [Edge.map_edge, hf, hg, hκ, edgeAct_edgeMk] at this
  rw [FinPointed.act_comp, this]

lemma isValid_nerveEquiv_symm {n : FinPointed.{u}} {a : ℕ} :
    IsValid (nerveEquiv.symm (op n)) a ↔ a < n.len + 1 := isValid_mk₀_iff

private lemma act_inv_act {m n : FinPointed.{u}} (α : n ⟶ m) [IsIso α] {a : ℕ}
    (ha : a < n.len + 1) : (inv α).act (α.act a) = a := by
  rw [← FinPointed.act_comp, IsIso.hom_inv_id, FinPointed.act_id_of_lt ha]

private lemma act_ne_zero {m n : FinPointed.{u}} (α : n ⟶ m) [IsIso α] {a : ℕ}
    (ha : a < n.len + 1) (ha₀ : a ≠ 0) : α.act a ≠ 0 := fun h ↦ ha₀ (by
  rw [← act_inv_act α ha, h, FinPointed.Hom.act_zero])

private lemma eq_of_isIso {m n : FinPointed.{u}} (α : n ⟶ m) [IsIso α] : m = n := by
  have key {m n : FinPointed.{u}} (α : n ⟶ m) [IsIso α] : n.len ≤ m.len := by
    have : Function.Injective fun a : Fin (n.len + 1) ↦
        (⟨α.act a, FinPointed.Hom.act_lt α a⟩ : Fin (m.len + 1)) := fun a b h ↦ Fin.ext (by
      rw [← act_inv_act α a.isLt, ← act_inv_act α b.isLt]
      exact congrArg _ (congrArg Fin.val h))
    simpa using Fintype.card_le_of_injective _ this
  exact congrArg FinPointed.mk (le_antisymm (key (inv α)) (key α))

/-- The permutation given by an automorphism of a pointed set. -/
private noncomputable def permOfIso {n : FinPointed.{u}} (α : n ⟶ n) [IsIso α] :
    Equiv.Perm (Fin n.len) :=
  .ofBijective (fun k ↦ ⟨α.act (k + 1) - 1, by
    have := FinPointed.Hom.act_lt α (k + 1)
    have := act_ne_zero α (a := k + 1) (by omega) (by omega)
    omega⟩) (Finite.injective_iff_bijective.1 fun k l h ↦ Fin.ext (by
      have hk := act_ne_zero α (a := k + 1) (by omega) (by omega)
      have hl := act_ne_zero α (a := l + 1) (by omega) (by omega)
      have h' : α.act (k + 1) = α.act (l + 1) := by
        have := congrArg Fin.val h
        dsimp only at this
        omega
      have := act_inv_act α (a := k + 1) (by omega)
      rw [h', act_inv_act α (by omega)] at this
      omega))

private lemma permOfIso_apply {n : FinPointed.{u}} (α : n ⟶ n) [IsIso α] (k : Fin n.len) :
    (permOfIso α k : ℕ) + 1 = α.act (k + 1) := by
  have := act_ne_zero α (a := k + 1) (by omega) (by omega)
  change α.act (k + 1) - 1 + 1 = _
  omega

private lemma eq_id_of_isIso (α : FinPointed.mk.{u} 1 ⟶ .mk 1) [IsIso α] : α = 𝟙 _ := by
  refine FinPointed.hom_ext_act fun a (ha : a < 2) ↦ ?_
  rw [FinPointed.act_id_of_lt ha]
  have h₀ := act_ne_zero α (a := 1) (by decide) one_ne_zero
  have h₁ : α.act 1 < 2 := FinPointed.Hom.act_lt α 1
  interval_cases a
  · exact FinPointed.Hom.act_zero α
  · omega

variable [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- The inclusions `x_i ⟶ a` of the entries of a tuple `a` indexed by `⟨n⟩`: maps over the inert
projections `ρ i` all of whose components are equivalences. -/
structure Entries (n : FinPointed.{u}) (a : (tuple C) _⦋0⦌) where
  /-- The tuple is indexed by `⟨n⟩`. -/
  proj_app : (proj C).app _ a = nerveEquiv.symm (op n)
  /-- The entries, as tuples of length one. -/
  entry : Fin n.len → (tuple C) _⦋0⦌
  /-- The inclusions of the entries. -/
  edge (i : Fin n.len) : (tuple C).Edge (entry i) a
  proj_app_edge (i : Fin n.len) :
    (proj C).app _ (edge i).edge = (nerve.edgeMk (FinPointed.ρ i).op).edge
  isEquivalence_component (i : Fin n.len) (b : ℕ) (h) :
    (Edge.mk' (component (edge i).edge b h)).IsEquivalence

/-- The entries of a tuple of length two. -/
def Entries.pair {a b₁ b₂ : (tuple C) _⦋0⦌} (j₁ : (tuple C).Edge b₁ a) (j₂ : (tuple C).Edge b₂ a)
    (ha : (proj C).app _ a = nerveEquiv.symm (op (.mk 2)))
    (h₁ : (proj C).app _ j₁.edge = (nerve.edgeMk (FinPointed.ρ (n := .mk 2) 0).op).edge)
    (h₂ : (proj C).app _ j₂.edge = (nerve.edgeMk (FinPointed.ρ (n := .mk 2) 1).op).edge)
    (hc₁ : ∀ b h, (Edge.mk' (component j₁.edge b h)).IsEquivalence)
    (hc₂ : ∀ b h, (Edge.mk' (component j₂.edge b h)).IsEquivalence) : Entries (.mk 2) a where
  proj_app := ha
  entry (i : Fin 2) := match i with
    | 0 => b₁
    | 1 => b₂
  edge (i : Fin 2) := match i with
    | 0 => j₁
    | 1 => j₂
  proj_app_edge (i : Fin 2) := match i with
    | 0 => h₁
    | 1 => h₂
  isEquivalence_component (i : Fin 2) := match i with
    | 0 => hc₁
    | 1 => hc₂

/-- The entries of the constant tuple `(x, …, x)`. -/
def constantEntries (x : C _⦋0⦌) (n : FinPointed.{u}) :
    Entries n ((diagonalAt C (ComposableArrows.mk₀ (op n))).app _ x) where
  proj_app := (congrArg ((proj C).app _) (diagonalAt_app_zero _ x)).trans
    (proj_app_diagonal_app (n := op ⦋0⦌) _)
  entry _ := (single C).app _ x
  edge i := constantEdge x (FinPointed.ρ i)
  proj_app_edge _ := proj_app_diagonal_app _
  isEquivalence_component _ b h :=
    (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id x) (e' := Edge.mk' _)
      (component_diagonal_app _ b h).symm).1 (Edge.isEquivalence_id x)

/-- Every tuple has a family of entries. -/
theorem exists_entries (a : (tuple C) _⦋0⦌) : ∃ n, Nonempty (Entries n a) := by
  obtain ⟨n, hn⟩ := exists_proj_app_eq a
  have key (i : Fin n.len) := exists_isCartesian_lift_of_existsUnique a
    ((nerve.edgeMk (FinPointed.ρ i).op).ofEq rfl hn.symm) fun x hx hx₀ ↦ by
      obtain ⟨c, hc, hc'⟩ := (FinPointed.isInert_ρ i).existsUnique_act
        (isValid_nerveEquiv_symm.1 hx) hx₀
      have hv (d : ℕ) : IsValid ((proj C).app _ a) d ↔ d < n.len + 1 := by
        rw [hn, isValid_nerveEquiv_symm]
      exact ⟨c, ⟨(hv c).2 hc.1, hc.2⟩, fun d hd ↦ hc' d ⟨(hv d).1 hd.1, hd.2⟩⟩
  choose w f _ hf hc _ using key
  exact ⟨n, ⟨⟨hn, w, f, hf, hc⟩⟩⟩

variable {n : FinPointed.{u}} {b a : (tuple C) _⦋0⦌}

omit [Quasicategory C] in
private lemma isIso_of_mem_edges {m n : FinPointed.{u}} {α : n ⟶ m} {t : (tuple C) _⦋1⦌}
    (ht : t ∈ edges E) (h : (proj C).app _ t = (nerve.edgeMk α.op).edge) : IsIso α := by
  have := ht.1
  rw [Edge.isEquivalence_iff_of_edge_eq (e' := nerve.edgeMk α.op) (by exact h),
    nerve.isEquivalence_edgeMk_iff] at this
  exact (isIso_op_iff _).1 this

omit [Quasicategory C] in
/-- A map of tuples over an isomorphism whose target has length one is given by an edge of `C`. -/
lemma exists_single_app_eq_of_mem_edges {f : (tuple C) _⦋1⦌} (hf : f ∈ edges E)
    (h : (proj C).app _ ((tuple C).δ 0 f) = nerveEquiv.symm (op (.mk 1))) :
    ∃ g ∈ E, f = (single C).app _ g := by
  obtain ⟨l, hl⟩ := exists_proj_app_eq ((tuple C).δ 1 f)
  obtain ⟨β, hβ⟩ := exists_proj_app_edge_eq (Edge.mk' f) hl h
  rw [Edge.mk'_edge] at hβ
  have := isIso_of_mem_edges hf hβ
  obtain rfl := eq_of_isIso β
  obtain rfl := eq_id_of_isIso β
  obtain ⟨g, rfl⟩ := exists_single_app_eq (C := C) (t := f) (by
    rw [hβ, op_id, nerve.edgeMk_id]
    rfl)
  have h : edgeAct ((proj C).app _ ((single C).app _ g)) 1 ≠ 0 := by
    rw [hβ, edgeAct_edgeMk, FinPointed.act_id_of_lt (by decide)]
    exact one_ne_zero
  exact ⟨g, Set.mem_of_eq_of_mem (component_diagonalAt_app _ g 1 _).symm (hf.2 1 h), rfl⟩

/-- **Base change of a map of tuples to an entry of the target.** Let `f : b ⟶ a` be a map of tuples
over an isomorphism whose components lie in `E`, and `x_k` the entries of `a`. The base change of
`f` along the inclusion `x_k ⟶ a` is an edge of `C` in `E`, and its projection to `b` is the
inclusion of the entry of `b` which corresponds to `k`. -/
theorem Entries.exists_isPullbackSquare (hE : IsGeometricSetup C E)
    (e : Entries n a) (f : (tuple C).Edge b a) (hf : f.edge ∈ edges E) :
    ∃ (e' : Entries n b) (σ : Equiv.Perm (Fin n.len)) (s : Fin n.len → (Δ[1] ⊗ Δ[1] ⟶ tuple C))
      (g : Fin n.len → C _⦋1⦌), ∀ k, IsPullbackSquare (s k) ∧
        (square.edgeSnd (s k) 1).edge = (e.edge k).edge ∧
        (square.edgeFst (s k) 1).edge = f.edge ∧
        (square.edgeSnd (s k) 0).edge = (e'.edge (σ k)).edge ∧
        g k ∈ E ∧ (square.edgeFst (s k) 0).edge = (single C).app _ (g k) := by
  obtain ⟨m, hm⟩ := exists_proj_app_eq b
  obtain ⟨α, hα⟩ := exists_proj_app_edge_eq f hm e.proj_app
  have := isIso_of_mem_edges hf hα
  obtain rfl := eq_of_isIso α
  choose s hs using fun k ↦ exists_isPullbackSquare_of_edge hE (e.edge k) f hf (by
    intro w w' hw hw' h h₀
    rw [e.proj_app, isValid_nerveEquiv_symm] at hw hw'
    rw [e.proj_app_edge, edgeAct_edgeMk, edgeAct_edgeMk] at h
    rw [e.proj_app_edge, edgeAct_edgeMk] at h₀
    exact ((FinPointed.isInert_ρ k).existsUnique_act (FinPointed.Hom.act_lt _ w) h₀).unique
      ⟨hw, rfl⟩ ⟨hw', h.symm⟩)
  choose h₁ h₂ h₃ hp _ h₅ _ using hs
  have key (k : Fin m.len) : (proj C).app _ (square.edgeSnd (s k) 0).edge =
        (nerve.edgeMk (FinPointed.ρ (permOfIso α k)).op).edge ∧
      ∃ g ∈ E, (square.edgeFst (s k) 0).edge = (single C).app _ g := by
    obtain ⟨l, hl⟩ := exists_proj_app_eq (square.vertex (s k) 0 0)
    have h₁₀ : (proj C).app _ (square.vertex (s k) 1 0) = nerveEquiv.symm (op (.mk 1)) := by
      rw [← (square.edgeSnd (s k) 1).src_eq, h₁, δ_naturality_apply, e.proj_app_edge]
      exact (nerve.edgeMk _).src_eq
    have h₀₁ : (proj C).app _ (square.vertex (s k) 0 1) = nerveEquiv.symm (op m) := by
      rw [← (square.edgeFst (s k) 1).src_eq, h₂, f.src_eq, hm]
    obtain ⟨β, hβ⟩ := exists_proj_app_edge_eq (square.edgeFst (s k) 0) hl h₁₀
    obtain ⟨γ, hγ⟩ := exists_proj_app_edge_eq (square.edgeSnd (s k) 0) hl h₀₁
    have := isIso_of_mem_edges (h₃ k) hβ
    obtain rfl := eq_of_isIso β
    obtain rfl := eq_id_of_isIso β
    refine ⟨?_, ?_⟩
    · have hc (a : ℕ) : γ.act (α.act a) = (FinPointed.ρ k).act a := by
        obtain ⟨d, ⟨c⟩, ⟨c'⟩⟩ := square.exists_compStruct_diagonal (s k)
        have h := (edgeAct_edgeAct (c'.map (proj C)) a).trans
          (edgeAct_edgeAct (c.map (proj C)) a).symm
        simp only [Edge.map_edge, h₁, h₂, hα, hβ, hγ, e.proj_app_edge, edgeAct_edgeMk] at h
        rw [h, FinPointed.act_id_of_lt (FinPointed.Hom.act_lt _ _)]
      have : γ = FinPointed.ρ (permOfIso α k) := FinPointed.hom_ext_act fun a ha ↦ by
        have hα (a : ℕ) (ha : a < m.len + 1) : α.act ((inv α).act a) = a := by
          rw [← FinPointed.act_comp, IsIso.inv_hom_id, FinPointed.act_id_of_lt ha]
        have h := hc ((inv α).act a)
        rw [hα a ha] at h
        rw [h, corrOperad.act_ρ k (FinPointed.Hom.act_lt _ _), corrOperad.act_ρ _ ha,
          permOfIso_apply]
        refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
        · rw [← h, hα a ha]
        · rw [h, act_inv_act α (by omega)]
      rw [hγ, this]
    · exact exists_single_app_eq_of_mem_edges (h₃ k)
        ((congrArg _ (square.edgeFst (s k) 0).tgt_eq).trans h₁₀)
  choose hγ g hg hgE using key
  have hv (j : Fin m.len) : square.vertex (s j) 0 1 = b := by
    rw [← (square.edgeFst (s j) 1).src_eq, h₂, f.src_eq]
  refine ⟨⟨hm, fun j ↦ square.vertex (s ((permOfIso α).symm j)) 0 0,
    fun j ↦ (square.edgeSnd (s ((permOfIso α).symm j)) 0).ofEq rfl (hv _), fun j ↦ ?_,
    fun j ↦ h₅ _ (e.isEquivalence_component _)⟩, permOfIso α, s, g,
    fun k ↦ ⟨hp k, h₁ k, h₂ k, ?_, hg k, hgE k⟩⟩
  · refine (hγ _).trans ?_
    rw [Equiv.apply_symm_apply]
  · change _ = (square.edgeSnd (s ((permOfIso α).symm (permOfIso α k))) 0).edge
    rw [Equiv.symm_apply_apply]

omit [Quasicategory C] in
lemma Entries.proj_app_entry (e : Entries n a) (i : Fin n.len) :
    (proj C).app _ (e.entry i) = nerveEquiv.symm (op (.mk 1)) := by
  rw [← (e.edge i).src_eq, δ_naturality_apply, e.proj_app_edge]
  exact (nerve.edgeMk _).src_eq

omit [Quasicategory C] in
lemma Entries.edgeAct_edge (e : Entries n a) (i : Fin n.len) :
    edgeAct ((proj C).app _ (e.edge i).edge) (i + 1) = 1 := by
  rw [e.proj_app_edge, edgeAct_edgeMk, corrOperad.act_ρ i (by omega), ite_eq_left rfl]

/-- In a square of tuples whose edges in the second direction have equivalences as components, a
component of one of the edges in the first direction is an equivalence exactly when the
corresponding component of the other one is. -/
lemma isEquivalence_component_edgeFst_iff (s : Δ[1] ⊗ Δ[1] ⟶ tuple C)
    (h₀ : ∀ b h, (Edge.mk' (component (square.edgeSnd s 0).edge b h)).IsEquivalence)
    (h₁ : ∀ b h, (Edge.mk' (component (square.edgeSnd s 1).edge b h)).IsEquivalence) (b : ℕ)
    (hb : edgeAct ((proj C).app _ (square.edgeFst s 0).edge)
      (edgeAct ((proj C).app _ (square.edgeSnd s 1).edge) b) ≠ 0)
    (hb' : edgeAct ((proj C).app _ (square.edgeFst s 1).edge) b ≠ 0) :
    (Edge.mk' (component _ _ hb)).IsEquivalence ↔ (Edge.mk' (component _ _ hb')).IsEquivalence := by
  obtain ⟨d, ⟨c⟩, ⟨c'⟩⟩ := square.exists_compStruct_diagonal s
  have hd : edgeAct ((proj C).app _ d.edge) b ≠ 0 := by
    rw [← Edge.map_edge, ← edgeAct_edgeAct (c.map (proj C)) b]
    exact hb
  obtain ⟨t, k₀, k₂, ht₂, ht₀, ht₁⟩ := exists_component_of_compStruct c b hd
  obtain ⟨t', k₀', k₂', ht₂', ht₀', ht₁'⟩ := exists_component_of_compStruct c' b hd
  have e₀ := h₁ b k₀
  have e₂ := h₀ _ k₂'
  rw [← ht₀] at e₀
  rw [← ht₂'] at e₂
  trans (Edge.mk' (component _ _ hd)).IsEquivalence
  · constructor <;> intro h
    · rw [← ht₁]
      exact Edge.isEquivalence_mk'_δ_one _ (by rwa [ht₂]) e₀
    · rw [← ht₂]
      exact Edge.isEquivalence_mk'_δ_two _ e₀ (by rwa [ht₁])
  · constructor <;> intro h
    · rw [← ht₀']
      exact Edge.isEquivalence_mk'_δ_zero _ e₂ (by rwa [ht₁'])
    · rw [← ht₁']
      exact Edge.isEquivalence_mk'_δ_one _ e₂ (by rwa [ht₀'])

/-- The base change of a map of tuples to the entry `i` is an equivalence exactly when the
component at `i` is one. -/
theorem Entries.isEquivalence_iff_of_isBaseChange (hE : IsGeometricSetup C E) (e : Entries n a)
    (i : Fin n.len) (f : (tuple C).Edge b a) (hf : f.edge ∈ edges E) {f' : (tuple C) _⦋1⦌}
    (h : IsBaseChange f.edge (e.edge i).edge f') : (Edge.mk' f').IsEquivalence ↔
      ∀ h, (Edge.mk' (component f.edge (i + 1) h)).IsEquivalence := by
  obtain ⟨e', σ, s, g, hs⟩ := e.exists_isPullbackSquare hE f hf
  obtain ⟨hp, h₁, h₂, h₃, -, hgs⟩ := hs i
  have hs := hp.isBaseChange
  rw [h₁, h₂] at hs
  trans (Edge.mk' ((single C).app _ (g i))).IsEquivalence
  · rw [← hgs]
    exact ⟨h.isEquivalence_of_isBaseChange hs, hs.isEquivalence_of_isBaseChange h⟩
  have key (hb) (hb') := isEquivalence_component_edgeFst_iff (s i)
    (fun b ↦ by rw [h₃]; exact e'.isEquivalence_component _ b)
    (fun b ↦ by rw [h₁]; exact e.isEquivalence_component _ b) (i + 1) hb hb'
  have hfE : (f.map (proj C)).IsEquivalence := (Edge.isEquivalence_mk'_edge_iff _).1 hf.1
  have hfi : edgeAct ((proj C).app _ f.edge) (i + 1) ≠ 0 :=
    edgeAct_ne_zero_of_isEquivalence hfE (by rw [e.proj_app, isValid_nerveEquiv_symm]; omega)
      (by omega)
  have hone : edgeAct ((proj C).app _ (square.edgeSnd (s i) 1).edge) (i + 1) = 1 := by
    rw [h₁, e.edgeAct_edge]
  have h1 : edgeAct ((proj C).app _ ((single C).app _ (g i))) 1 ≠ 0 := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      show single C ≫ proj C = _ from diagonalAt_proj _]
    exact one_ne_zero
  have h1' : edgeAct ((proj C).app _ (square.edgeFst (s i) 0).edge)
      (edgeAct ((proj C).app _ (square.edgeSnd (s i) 1).edge) (i + 1)) ≠ 0 := by
    rwa [hone, hgs]
  have hfi' : edgeAct ((proj C).app _ (square.edgeFst (s i) 1).edge) (i + 1) ≠ 0 := by rwa [h₂]
  have hcg : component _ _ h1' = g i :=
    (component_congr hgs hone h1').trans (component_diagonalAt_app _ _ _ h1)
  have := key h1' hfi'
  rw [hcg, component_congr h₂ rfl hfi'] at this
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (this.trans ⟨fun h _ ↦ h, fun h ↦ h hfi⟩)
  · have := tuple.isEquivalence_component h 1 h1
    exact (component_diagonalAt_app _ (g i) 1 h1 : component _ _ h1 = _) ▸ this
  · exact (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' (g i)).map (single C))
      (e' := Edge.mk' ((single C).app _ (g i))) rfl).1 (h.map (single C))

/-- A map of tuples is an equivalence if its base changes to the entries of the target are. -/
theorem Entries.isEquivalence_of_isBaseChange (hE : IsGeometricSetup C E) (e : Entries n a)
    (f : (tuple C).Edge b a) (hf : f.edge ∈ edges E)
    (h : ∀ i f', IsBaseChange f.edge (e.edge i).edge f' → (Edge.mk' f').IsEquivalence) :
    f.IsEquivalence := by
  refine (Edge.isEquivalence_mk'_edge_iff _).1 (isEquivalence_of_component hf.1 fun j hj ↦ ?_)
  have hv := isValid_of_edgeAct_ne_zero _ hj
  rw [← δ_naturality_apply, f.tgt_eq, e.proj_app, isValid_nerveEquiv_symm] at hv
  have h₀ : j ≠ 0 := fun h₀ ↦ hj (by rw [h₀, edgeAct_zero])
  obtain ⟨i, rfl⟩ : ∃ i : Fin n.len, j = i + 1 := ⟨⟨j - 1, by omega⟩, by dsimp only; omega⟩
  obtain ⟨e', σ, s, g, hs⟩ := e.exists_isPullbackSquare hE f hf
  obtain ⟨hp, h₁, h₂, -⟩ := hs i
  have hs := hp.isBaseChange
  rw [h₁, h₂] at hs
  exact (e.isEquivalence_iff_of_isBaseChange hE i f hf hs).1 (h i _ hs) hj

end SSet.tuple
