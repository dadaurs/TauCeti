/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cospan
import TauCeti.AlgebraicTopology.Quasicategory.Limit.FiniteOver
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Insertion

/-!
# Extending a poset-shaped diagram by a factorization over a pullback

Let `(C, E)` be a geometric setup on a quasicategory. The limit of a diagram whose shape is a
poset retracting onto a cospan `a ⟶ c ⟵ b`, and which sends both edges of the cospan to `E`,
exists and projects to the values at `a` and `b` by edges of `E`
(`SSet.IsGeometricSetup.exists_isLimit_of_cospan`).

Let moreover `(C, E₀)` be a geometric setup with `E ⊆ E₀` and let `E'` be a class of edges such that
every edge in `E₀` is an edge of `E'` followed by an edge of `E`. A diagram on a subset `S` of a
poset extends to a new element `y` such that the edge to `y` from its predecessor lies in `E'` and
the edges from `y` to its two successors `a` and `b` lie in `E`
(`SSet.IsGeometricSetup.exists_extension_insert`).

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 4.
-/

public section

universe u

open CategoryTheory Simplicial Opposite CategoryTheory.nerve

namespace SSet.IsGeometricSetup

open slice

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} [Quasicategory C] (hE : IsGeometricSetup C E)
include hE

/-- **Limits over a poset retracting onto a cospan.** The limit of a diagram on the nerve of a
preorder which retracts onto a cospan `a ⟶ c ⟵ b` exists if the diagram sends `a ≤ c` and `b ≤ c`
to `E`, and it projects to the values at `a` and `b` by edges of `E`. -/
theorem exists_isLimit_of_cospan {A : Type u} [Preorder A] (F : nerve A ⟶ C) {a b c : A}
    (hac : a ≤ c) (hbc : b ≤ c) (χ : A →o Fin 3) (ha : χ a = 0) (hb : χ b = 1) (hc : χ c = 2)
    (h₀ : ∀ w, χ w = 0 → a ≤ w) (h₁ : ∀ w, χ w = 1 → b ≤ w) (h₂ : ∀ w, χ w = 2 → c ≤ w)
    (h₀₁ : ∀ w w', χ w = 0 → χ w' = 1 → ¬ w ≤ w')
    (hFa : F.app _ (leEdge hac).edge ∈ E) (hFb : F.app _ (leEdge hbc).edge ∈ E) :
    ∃ d : (slice F) _⦋0⦌, IsLimit F d ∧ (leg d (vert a)).edge ∈ E ∧ (leg d (vert b)).edge ∈ E := by
  let r := cospan hac hbc ≫ F
  have hFb' : SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ r) ∈ E := by
    rwa [ι₁₂_cospan_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hFa' : SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ r) ∈ E := by
    rwa [ι₀₂_cospan_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  obtain ⟨σ, hσr, hσ⟩ := hE.exists_isPullbackSquare r hFb'
  let c₀ : (slice r) _⦋0⦌ :=
    slice.objEquiv.symm ⟨square.coneIso.hom ≫ σ, (square.cospan_def σ).symm.trans hσr⟩
  have hc₀ : (slice.objEquiv c₀).val = square.coneIso.hom ≫ σ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hlim : IsLimit r c₀ := (isPullbackSquare_iff_isLimit hσr).1 hσ
  have hrlp := rlp_map_of_leftAnodyneExtensions F
    (leftAnodyneExtensions_cospan hac hbc χ ha hb hc h₀ h₁ h₂ h₀₁)
  obtain ⟨d, hd⟩ := exists_app_eq_of_rlp hrlp c₀
  have hleg (k) : (leg d ((cospan hac hbc).app _ k)).edge = (leg c₀ k).edge := by
    rw [← hd, leg_eq_edge, leg_eq_edge, edge_map_app]
    rfl
  refine ⟨d, (isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms hrlp d).1
    (hd ▸ (isLimit_iff _).1 hlim)), ?_, ?_⟩
  · rw [← cospan_app_source_zero hac hbc, hleg, horn₂₂.δ_one_yonedaEquiv_ι₀₂,
      square.leg_horn_const_zero_edge hc₀]
    refine hE.mem_of_isPullbackSquare hσ ?_
    rwa [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hσr]
  · rw [← cospan_app_source_one hac hbc, hleg, horn₂₂.δ_one_yonedaEquiv_ι₁₂,
      square.leg_horn_const_one_edge hc₀]
    refine hE.edgeSnd_mem_of_isPullbackSquare hσ ?_
    rwa [square.edgeSnd_edge, ← square.ι_one_comp_cospan, hσr]

/-- **Extending a diagram by a factorization over a pullback.** Let every edge in `E₀` be an
edge of `E'` followed by an edge of `E`. Let `F` be a diagram on the nerve of a subset `S` of a
poset and let `y ∉ S`, with greatest element `u` of `S` below `y`. Suppose that the elements of `S`
above `y` retract onto a cospan `a ⟶ c ⟵ b` which `F` sends to `E`, and that `F` sends `u ≤ a` to
`E₀`. Then `F` extends to `S ∪ {y}` with `u ≤ y` sent to `E'` and `y ≤ a`, `y ≤ b` sent to `E`. -/
theorem exists_extension_insert {E₀ E' : Set (C _⦋1⦌)}
    (hE₀ : IsGeometricSetup C E₀) (hE₀' : E ⊆ E₀)
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E₀ → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E' ∧ p.edge ∈ E)
    {P : Type u} [PartialOrder P] {S : Set P} {y : P} (hy : y ∉ S) (F : nerve S ⟶ C)
    {u : P} (hu : IsGreatest (below S y) u) {a b c : above S y}
    (hac : a ≤ c) (hbc : b ≤ c) (χ : above S y →o Fin 3)
    (ha : χ a = 0) (hb : χ b = 1) (hc : χ c = 2)
    (h₀ : ∀ w, χ w = 0 → a ≤ w) (h₁ : ∀ w, χ w = 1 → b ≤ w) (h₂ : ∀ w, χ w = 2 → c ≤ w)
    (h₀₁ : ∀ w w', χ w = 0 → χ w' = 1 → ¬ w ≤ w')
    (hFa : F.app _ (leEdge (x := (⟨a.val, a.property.1⟩ : S)) (y := ⟨c.val, c.property.1⟩)
      hac).edge ∈ E)
    (hFb : F.app _ (leEdge (x := (⟨b.val, b.property.1⟩ : S)) (y := ⟨c.val, c.property.1⟩)
      hbc).edge ∈ E)
    (hFu : F.app _ (leEdge (x := (⟨u, hu.1.1⟩ : S)) (y := ⟨a.val, a.property.1⟩)
      (hu.1.2.le.trans a.property.2.le)).edge ∈ E₀) :
    ∃ G : nerve (insert y S : Set P) ⟶ C, setMap (Set.subset_insert y S) ≫ G = F ∧
      G.app _ (leEdge (x := (⟨u, Set.mem_insert_of_mem y hu.1.1⟩ : (insert y S : Set P)))
        (y := ⟨y, Set.mem_insert y S⟩) hu.1.2.le).edge ∈ E' ∧
      G.app _ (leEdge (x := (⟨y, Set.mem_insert y S⟩ : (insert y S : Set P)))
        (y := ⟨a.val, Set.mem_insert_of_mem y a.property.1⟩) a.property.2.le).edge ∈ E ∧
      G.app _ (leEdge (x := (⟨y, Set.mem_insert y S⟩ : (insert y S : Set P)))
        (y := ⟨b.val, Set.mem_insert_of_mem y b.property.1⟩) b.property.2.le).edge ∈ E := by
  obtain ⟨d, hd, hda, hdb⟩ := hE.exists_isLimit_of_cospan (setMap (above_subset S y) ≫ F) hac hbc
    χ ha hb hc h₀ h₁ h₂ h₀₁ (by rwa [NatTrans.comp_app, ConcreteCategory.comp_apply,
      setMap_app_leEdge]) (by rwa [NatTrans.comp_app, ConcreteCategory.comp_apply,
      setMap_app_leEdge])
  obtain ⟨m, hm⟩ := hd.exists_extension_insert hy F hu
  -- The induced edge to the limit lies in `E₀` by cancellation.
  have hm₀ : m.edge ∈ E₀ := by
    obtain ⟨G, hG, hGu, hGw⟩ := hm m (Edge.id _) (Edge.CompStruct.compId m)
    obtain ⟨e, ⟨he⟩, h⟩ := hGw a.val a.property
    obtain ⟨k⟩ := (nonempty_compStruct_iff
      (homOfLE (show (⟨u, Set.mem_insert_of_mem y hu.1.1⟩ : (insert y S : Set P)) ≤
        ⟨y, Set.mem_insert y S⟩ from hu.1.2.le))
      (homOfLE (show (⟨y, Set.mem_insert y S⟩ : (insert y S : Set P)) ≤
        ⟨a.val, Set.mem_insert_of_mem y a.property.1⟩ from a.property.2.le))
      (homOfLE (hu.1.2.le.trans a.property.2.le))).2 rfl
    refine hGu ▸ hE₀.mem_of_postcomp (k.map G) (Set.mem_of_eq_of_mem h (hE₀.mem_of_compStruct
      he (hE₀.mem_of_isEquivalence _ (Edge.isEquivalence_id _)) (hE₀' hda))) ?_
    refine Set.mem_of_eq_of_mem ?_ hFu
    rw [← hG, NatTrans.comp_app, ConcreteCategory.comp_apply, setMap_app_leEdge]
    rfl
  obtain ⟨x, q, p, ⟨hqp⟩, hq, hp⟩ := hfac m hm₀
  obtain ⟨G, hG, hGu, hGw⟩ := hm q p hqp
  refine ⟨G, hG, hGu ▸ hq, ?_, ?_⟩
  · obtain ⟨e, ⟨he⟩, h⟩ := hGw a.val a.property
    exact h ▸ hE.mem_of_compStruct he hp hda
  · obtain ⟨e, ⟨he⟩, h⟩ := hGw b.val b.property
    exact h ▸ hE.mem_of_compStruct he hp hdb

end SSet.IsGeometricSetup
