/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine

import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square

/-!
# Colimits of sequences in a quasicategory

A sequence `x 0 ⟶ x 1 ⟶ ⋯` of edges of a quasicategory is a diagram indexed by the infinite spine.
We say that a family of edges `l n : x n ⟶ z` exhibits `z` as the colimit of the sequence if there
is a colimit cocone over this diagram whose legs are homotopic to the edges `l n`. This property
only depends on the classes of the edges in the homotopy category, and it is invariant under
equivalences of sequences, which are given by families of equivalences for which the squares commute
in the homotopy category.

## Main definitions

* `SSet.infiniteSpine.vertex`, `SSet.infiniteSpine.succEdge`: the vertices and edges of the infinite
  spine.
* `SSet.IsSequentialColimit f l`: the edges `l n` exhibit their target as the colimit of the
  sequence `f n`.

## Main results

* `SSet.infiniteSpine.exists_homotopy`: equivalences of sequences.
* `SSet.IsColimitCocone.isSequentialColimit`: the construction from a colimit cocone.
* `SSet.IsSequentialColimit.of_isEquivalence`: invariance under equivalences of sequences.
* `SSet.IsSequentialColimit.of_map`: categorical equivalences reflect colimits of sequences.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.13 and Proposition 4.4.2.6.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}}

namespace infiniteSpine

/-- The `n`-th edge of the infinite spine, as a `1`-simplex. -/
private noncomputable def edgeSimplex (n : ℕ) : infiniteSpine.{u} _⦋1⦌ :=
  yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ edge n)

/-- The `n`-th vertex of the infinite spine. -/
noncomputable def vertex (n : ℕ) : infiniteSpine.{u} _⦋0⦌ :=
  yonedaEquiv (join.inl _ _ ≫ edge n)

/-- The `n`-th edge of the infinite spine, from the vertex `n` to the vertex `n + 1`. -/
noncomputable def succEdge (n : ℕ) : Edge (vertex.{u} n) (vertex (n + 1)) :=
  Edge.mk (edgeSimplex n)
    (by rw [edgeSimplex, ← stdSimplex.yonedaEquiv_δ_comp,
      reassoc_of% join.δ_one_comp_stdSimplexIso_inv, vertex])
    (by rw [edgeSimplex, ← stdSimplex.yonedaEquiv_δ_comp,
      reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, inr_edge, vertex])

/-- The simplex underlying `SSet.infiniteSpine.succEdge`. -/
lemma succEdge_edge (n : ℕ) : (succEdge.{u} n).edge =
    yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ edge n) :=
  (rfl)

/-- The restriction of a diagram to the `n`-th edge. -/
lemma edge_comp (p : infiniteSpine.{u} ⟶ C) (n : ℕ) : edge n ≫ p =
    (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (p.app _ (succEdge n).edge) := by
  rw [succEdge_edge, ← yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The source of the `n`-th edge is the `n`-th vertex. -/
private lemma app_obj₀Equiv_symm_zero (n : ℕ) : ((join.stdSimplexIso 0 0).inv ≫ edge.{u} n).app _
    (stdSimplex.obj₀Equiv.symm 0) = vertex n := by
  rw [← (succEdge n).src_eq, succEdge_edge, ← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
  exact congrArg _ (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)

/-- The target of the `n`-th edge is the vertex `n + 1`. -/
private lemma app_obj₀Equiv_symm_one (n : ℕ) : ((join.stdSimplexIso 0 0).inv ≫ edge.{u} n).app _
    (stdSimplex.obj₀Equiv.symm 1) = vertex (n + 1) := by
  rw [← (succEdge n).tgt_eq, succEdge_edge, ← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
  exact congrArg _ (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)

/-- Every vertex of the infinite spine is the `n`-th vertex for some `n`. -/
lemma exists_vertex_eq (x : infiniteSpine.{u} _⦋0⦌) : ∃ n, vertex n = x := by
  obtain ⟨n, y, rfl⟩ := exists_edge_app_eq x
  obtain ⟨v, rfl⟩ := ((join.stdSimplexIso 0 0).app (.op ⦋0⦌)).toEquiv.symm.surjective y
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · exact ⟨n, (app_obj₀Equiv_symm_zero n).symm⟩
  · exact ⟨n + 1, (app_obj₀Equiv_symm_one n).symm⟩

/-- **Equivalences of sequences.** Let `p` and `q` be diagrams indexed by the infinite spine, and
let `a n` be edges from the values of `p` to the values of `q` such that the squares commute in the
homotopy category. Then there is a homotopy from `p` to `q` with components `a n`. -/
theorem exists_homotopy [Quasicategory C] {p q : infiniteSpine.{u} ⟶ C}
    (a : ∀ n, Edge (p.app _ (vertex n)) (q.app _ (vertex n)))
    (h : ∀ n, homMk ((succEdge n).map p) ≫ homMk (a (n + 1)) =
      homMk (a n) ≫ homMk ((succEdge n).map q)) :
    ∃ H : Homotopy p q, ∀ n, H.component (vertex n) = a n := by
  have hs (n : ℕ) : ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C,
      (square.edgeFst σ 0).edge = ((succEdge n).map p).edge ∧
      (square.edgeSnd σ 1).edge = (a (n + 1)).edge ∧
      (square.edgeSnd σ 0).edge = (a n).edge ∧
      (square.edgeFst σ 1).edge = ((succEdge n).map q).edge := by
    obtain ⟨m, ⟨s⟩⟩ := ((succEdge n).map p).exists_compStruct (a (n + 1))
    obtain ⟨s'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 ((h n).symm.trans (homMk_comp_homMk s))
    obtain ⟨σ, -, -, h₁, h₂, h₃, h₄⟩ := s.exists_square s'
    exact ⟨σ, h₁, h₂, h₃, h₄⟩
  choose σ h₁ h₂ h₃ h₄ using hs
  let φ (n : ℕ) : join (Δ[0] : SSet.{u}) Δ[0] ⟶ (ihom Δ[1]).obj C :=
    (join.stdSimplexIso 0 0).hom ≫ curry ((β_ _ _).hom ≫ σ n)
  have hφ (n : ℕ) : join.inr _ _ ≫ φ n = join.inl _ _ ≫ φ (n + 1) := by
    simp only [φ]
    rw [← join.δ_zero_comp_stdSimplexIso_inv, ← join.δ_one_comp_stdSimplexIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine (curry_natural_left _ _).symm.trans (Eq.trans (congrArg curry ?_)
      (curry_natural_left _ _))
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    exact congrArg ((β_ _ _).hom ≫ ·)
      ((square.δ_rev_tensorHom_id_comp_eq_iff (σ n) (σ (n + 1)) 1 0).2
        ((h₂ n).trans (h₃ (n + 1)).symm))
  let h : infiniteSpine ⊗ Δ[1] ⟶ C := (β_ _ _).hom ≫ uncurry (desc φ hφ)
  have hσ (n : ℕ) : ((join.stdSimplexIso 0 0).inv ≫ edge n) ▷ Δ[1] ≫ h = σ n := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, Category.assoc,
      edge_desc, Iso.inv_hom_id_assoc, uncurry_curry, SymmetricCategory.symmetry_assoc]
  have hext {f g : infiniteSpine ⟶ C}
      (h : ∀ n, ((join.stdSimplexIso 0 0).inv ≫ edge n) ≫ f =
        ((join.stdSimplexIso 0 0).inv ≫ edge n) ≫ g) : f = g :=
    hom_ext fun n ↦ (cancel_epi (join.stdSimplexIso 0 0).inv).1
      ((Category.assoc _ _ _).symm.trans ((h n).trans (Category.assoc _ _ _)))
  have hp (r : infiniteSpine ⟶ C) (n : ℕ) : ((join.stdSimplexIso 0 0).inv ≫ edge n) ≫ r =
      yonedaEquiv.symm ((succEdge n).map r).edge := by
    rw [Edge.map_edge, succEdge_edge, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
  let H : Homotopy p q := Homotopy.mk' h
    (hext fun n ↦ by
      rw [← ι₀_comp_assoc, hσ, hp, ← h₁, square.edgeFst_edge, Equiv.symm_apply_apply]
      rfl)
    (hext fun n ↦ by
      rw [← ι₁_comp_assoc, hσ, hp, ← h₄, square.edgeFst_edge, Equiv.symm_apply_apply]
      rfl)
  refine ⟨H, fun n ↦ Edge.ext ?_⟩
  rw [Homotopy.component_edge, ← h₃, square.edgeSnd_edge, ← hσ, ← app_obj₀Equiv_symm_zero]
  refine congrArg yonedaEquiv ?_
  change _ ≫ h = _
  simp

end infiniteSpine

open infiniteSpine

/-- An equivalence out of the restriction of a map along a monomorphism extends to an equivalence
out of the map. -/
private lemma exists_homotopy_extension [Quasicategory C] {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (g : L ⟶ C) {f : K ⟶ C} (H : Homotopy (i ≫ g) f) (hH : ∀ x, (H.component x).IsEquivalence) :
    ∃ (g' : L ⟶ C) (G : Homotopy g g'), i ≫ g' = f ∧ (∀ x, (G.component x).IsEquivalence) ∧
      ∀ x, (G.component (i.app _ x)).edge = (H.component x).edge := by
  let e := ((ihomEdgeEquiv _ _).symm H).ofEq (pre_app_app_ihomObj₀Equiv_symm i g).symm rfl
  have he : e.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2
    ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ by
      simpa only [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] using hH x)
  obtain ⟨y, e', he', hy⟩ := CategoricalFibration.exists_isEquivalence_lift _ e he
  obtain ⟨g', rfl⟩ := (ihomObj₀Equiv L C).symm.surjective y
  refine ⟨g', ihomEdgeEquiv _ _ e', ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine (ihomObj₀Equiv K C).symm.injective ((pre_app_app_ihomObj₀Equiv_symm i g').symm.trans ?_)
    rw [← e'.tgt_eq, δ_naturality_apply, hy]
    exact e.tgt_eq
  · rw [Homotopy.component_eq_ofEq_map_evalAt, Equiv.symm_apply_apply]
    exact (Edge.isEquivalence_ofEq_iff _ _).2 (he'.map _)
  · rw [Homotopy.component_eq_ofEq_map_evalAt, Homotopy.component_eq_ofEq_map_evalAt,
      Equiv.symm_apply_apply]
    refine (Edge.ofEq_edge _ _ _).trans (Eq.trans ?_ (Edge.ofEq_edge _ _ _).symm)
    rw [Edge.map_edge, Edge.map_edge, ← pre_app_comp_evalAt, NatTrans.comp_app_apply, hy]
    exact congrArg _ (Edge.ofEq_edge ((ihomEdgeEquiv _ _).symm H)
      (pre_app_app_ihomObj₀Equiv_symm i g).symm rfl)

/-- A family of edges `l n : x n ⟶ z` *exhibits `z` as the colimit* of the sequence of edges
`f n : x n ⟶ x (n + 1)` if there is a colimit cocone over this sequence, viewed as a diagram indexed
by the infinite spine, whose legs are homotopic to the edges `l n`. -/
def IsSequentialColimit {x : ℕ → C _⦋0⦌} (f : ∀ n, Edge (x n) (x (n + 1))) {z : C _⦋0⦌}
    (l : ∀ n, Edge (x n) z) : Prop :=
  ∃ (p : infiniteSpine ⟶ C) (c : (coslice p) _⦋0⦌), coslice.IsColimit p c ∧
    (∀ n, p.app _ (succEdge n).edge = (f n).edge) ∧
      ∀ n, ∃ l' : Edge (x n) z, l'.edge = (coslice.leg c (vertex n)).edge ∧ homMk l' = homMk (l n)

/-- A sequence of edges is a diagram indexed by the infinite spine. -/
private lemma exists_diagram {x : ℕ → C _⦋0⦌} (f : ∀ n, Edge (x n) (x (n + 1))) :
    ∃ p : infiniteSpine ⟶ C, ∀ n, p.app _ (succEdge n).edge = (f n).edge := by
  refine ⟨desc (fun n ↦ (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (f n).edge) fun n ↦ ?_,
    fun n ↦ ?_⟩
  · rw [← join.δ_zero_comp_stdSimplexIso_inv, ← join.δ_one_comp_stdSimplexIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    rw [(f n).tgt_eq, (f (n + 1)).src_eq]
  · rw [succEdge_edge, ← yonedaEquiv_comp, Category.assoc, edge_desc, Iso.inv_hom_id_assoc,
      Equiv.apply_symm_apply]

/-- The vertices of the sequence of edges given by a diagram. -/
private lemma eq_app_vertex {x : ℕ → C _⦋0⦌} {f : ∀ n, Edge (x n) (x (n + 1))}
    {p : infiniteSpine ⟶ C} (h : ∀ n, p.app _ (succEdge n).edge = (f n).edge) :
    x = fun n ↦ p.app _ (vertex n) := funext fun n ↦ by
  rw [← (f n).src_eq, ← h, ← δ_naturality_apply, (succEdge n).src_eq]

/-- Relations between classes of edges only depend on the underlying simplices. -/
private lemma homMk_comp_eq_of_edge_eq {x y z x' y' z' : C _⦋0⦌} {e₁ : Edge x y} {e₂ : Edge y z}
    {e₃ : Edge x z} {e₁' : Edge x' y'} {e₂' : Edge y' z'} {e₃' : Edge x' z'}
    (h : homMk e₁ ≫ homMk e₂ = homMk e₃) (h₁ : e₁.edge = e₁'.edge) (h₂ : e₂.edge = e₂'.edge)
    (h₃ : e₃.edge = e₃'.edge) : homMk e₁' ≫ homMk e₂' = homMk e₃' := by
  obtain rfl : x = x' := by rw [← e₁.src_eq, h₁, e₁'.src_eq]
  obtain rfl : y = y' := by rw [← e₁.tgt_eq, h₁, e₁'.tgt_eq]
  obtain rfl : z = z' := by rw [← e₂.tgt_eq, h₂, e₂'.tgt_eq]
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  obtain rfl := Edge.ext h₃
  exact h

namespace coslice.IsColimit

/-- The legs of a colimit cocone over a sequence exhibit its vertex as the colimit. -/
theorem isSequentialColimit {p : infiniteSpine ⟶ C} {c : (coslice p) _⦋0⦌} (hc : IsColimit p c) :
    IsSequentialColimit (fun n ↦ (succEdge n).map p) fun n ↦ leg c (vertex n) :=
  ⟨p, c, hc, fun _ ↦ rfl, fun _ ↦ ⟨_, rfl, rfl⟩⟩

/-- A colimit cocone can be moved along an equivalence of its vertex, which is composed with its
legs. -/
private lemma exists_leg_comp [Quasicategory C] {K : SSet.{u}} {p : K ⟶ C} {c : (coslice p) _⦋0⦌}
    (hc : IsColimit p c) {z : C _⦋0⦌} (b : Edge ((π p).app _ c) z) (hb : b.IsEquivalence) :
    ∃ c' : (coslice p) _⦋0⦌, IsColimit p c' ∧ (π p).app _ c' = z ∧
      ∀ k, ∃ l' : Edge (p.app _ k) z, l'.edge = (leg c' k).edge ∧
        homMk l' = homMk (leg c k) ≫ homMk b := by
  obtain ⟨c', rfl, e, he⟩ := _root_.SSet.LeftFibration.exists_edge_lift (π p) b
  obtain rfl : e.map (π p) = b := Edge.ext he
  exact ⟨c', (hc.isColimit_iff_isEquivalence_map_π e).2 hb, rfl,
    fun k ↦ ⟨_, rfl, (homMk_comp_homMk (legCompStruct e k)).symm⟩⟩

end coslice.IsColimit

/-- A colimit cocone indexed by `infiniteSpine ⋆ Δ[0]`, given by the edges of the sequence and by
the legs, exhibits its vertex as the colimit of the sequence. -/
theorem IsColimitCocone.isSequentialColimit {r : join infiniteSpine Δ[0] ⟶ C}
    (hr : IsColimitCocone r) {x : ℕ → C _⦋0⦌} {f : ∀ n, Edge (x n) (x (n + 1))} {z : C _⦋0⦌}
    {l : ∀ n, Edge (x n) z}
    (hf : ∀ n, edge n ≫ join.inl _ _ ≫ r = (join.coneIso 0).hom ≫ yonedaEquiv.symm (f n).edge)
    (hl : ∀ n, join.map (join.inl _ _ ≫ edge n) (𝟙 _) ≫ r =
      (join.coneIso 0).hom ≫ yonedaEquiv.symm (l n).edge) : IsSequentialColimit f l := by
  refine ⟨_, _, (isColimitCocone_iff_of_eq rfl).1 hr, fun n ↦ ?_, fun n ↦ ⟨l n, ?_, rfl⟩⟩
  · rw [succEdge_edge, ← yonedaEquiv_comp, Category.assoc, hf, join.coneIso_zero,
      Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  · rw [coslice.leg_edge, Equiv.apply_symm_apply, vertex, Equiv.symm_apply_apply, hl,
      join.coneIso_zero, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

namespace IsSequentialColimit

variable [Quasicategory C] {x : ℕ → C _⦋0⦌} {f : ∀ n, Edge (x n) (x (n + 1))} {z : C _⦋0⦌}
  {l : ∀ n, Edge (x n) z}

/-- **Colimits of sequences are invariant under equivalences.** Consider two sequences of edges with
cocones, and equivalences between their members and between the vertices of the cocones such that
all squares commute in the homotopy category. If the first cocone is a colimit, then so is the
second. -/
theorem of_isEquivalence (h : IsSequentialColimit f l) {y : ℕ → C _⦋0⦌}
    {g : ∀ n, Edge (y n) (y (n + 1))} {w : C _⦋0⦌} {l' : ∀ n, Edge (y n) w}
    (a : ∀ n, Edge (x n) (y n)) (ha : ∀ n, (a n).IsEquivalence) (b : Edge z w)
    (hb : b.IsEquivalence)
    (hf : ∀ n, homMk (f n) ≫ homMk (a (n + 1)) = homMk (a n) ≫ homMk (g n))
    (hl : ∀ n, homMk (l n) ≫ homMk b = homMk (a n) ≫ homMk (l' n)) :
    IsSequentialColimit g l' := by
  obtain ⟨p, c, hc, hp, hcl⟩ := h
  obtain rfl := eq_app_vertex hp
  obtain rfl : (fun n ↦ (succEdge n).map p) = f := funext fun n ↦ Edge.ext (hp n)
  obtain ⟨q, hq⟩ := exists_diagram g
  obtain rfl := eq_app_vertex hq
  obtain rfl : (fun n ↦ (succEdge n).map q) = g := funext fun n ↦ Edge.ext (hq n)
  obtain ⟨H, hH⟩ := infiniteSpine.exists_homotopy a hf
  have hH' (k) : (H.component k).IsEquivalence := by
    obtain ⟨n, rfl⟩ := exists_vertex_eq k
    exact hH n ▸ ha n
  obtain ⟨p', rfl⟩ : ∃ r, r = p := ⟨p, rfl⟩
  obtain ⟨r, hr, hrc⟩ : ∃ (r : join infiniteSpine Δ[0] ⟶ C) (hr : join.inl _ _ ≫ r = p'),
      c = coslice.objEquiv.symm ⟨r, hr⟩ :=
    ⟨_, (coslice.objEquiv c).property, (Equiv.symm_apply_apply _ _).symm⟩
  subst hr hrc
  obtain ⟨r', G, rfl, hG, hGH⟩ := exists_homotopy_extension (join.inl _ _) r H hH'
  have hc' : coslice.IsColimit _ (coslice.objEquiv.symm ⟨r', rfl⟩) :=
    (isColimitCocone_iff_of_eq rfl).1 ((isColimitCocone_iff_of_homotopy G hG).1
      ((isColimitCocone_iff_of_eq rfl).2 hc))
  -- The leg at `n` as an edge of the join.
  let c₀ : (coslice (join.inl infiniteSpine.{u} Δ[0])) _⦋0⦌ :=
    coslice.objEquiv.symm ⟨𝟙 _, Category.comp_id _⟩
  have hleg (s : join infiniteSpine Δ[0] ⟶ C) (n : ℕ) :
      ((coslice.leg c₀ (vertex n)).map s).edge = (coslice.leg
        (coslice.objEquiv.symm ⟨s, rfl⟩ : (coslice (join.inl _ _ ≫ s)) _⦋0⦌) (vertex n)).edge := by
    rw [Edge.map_edge, coslice.leg_edge, coslice.leg_edge, ← yonedaEquiv_comp]
    simp [c₀]
  have hπ (s : join infiniteSpine Δ[0] ⟶ C) : s.app _ ((coslice.π _).app _ c₀) = (coslice.π _).app _
      (coslice.objEquiv.symm ⟨s, rfl⟩ : (coslice (join.inl _ _ ≫ s)) _⦋0⦌) := by
    rw [← ((coslice.leg c₀ (vertex 0)).map s).tgt_eq, hleg, Edge.tgt_eq]
  obtain rfl : z = r.app _ ((coslice.π _).app _ c₀) := by
    obtain ⟨l₀, hl₀, -⟩ := hcl 0
    rw [← l₀.tgt_eq, hl₀, ← hleg, Edge.tgt_eq]
  have hl₀ (n) : homMk ((coslice.leg c₀ (vertex n)).map r) = homMk (l n) := by
    obtain ⟨l₀, hl₀, hl₀'⟩ := hcl n
    exact (congrArg homMk (Edge.ext ((hleg r n).trans hl₀.symm))).trans hl₀'
  let B := G.component ((coslice.π _).app _ c₀)
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk B).1 (hG _)
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk b).1 hb
  obtain ⟨b₀, hb₀⟩ := homMk_surjective (inv (homMk B) ≫ homMk b)
  have hb₀' : b₀.IsEquivalence := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, hb₀]
    infer_instance
  obtain ⟨c', hc₁, rfl, hc₂⟩ := hc'.exists_leg_comp (b₀.ofEq (hπ r') rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).2 hb₀')
  refine ⟨_, c', hc₁, fun _ ↦ rfl, fun n ↦ ?_⟩
  obtain ⟨l₁, hl₁, hl₂⟩ := hc₂ (vertex n)
  refine ⟨l₁, hl₁, ?_⟩
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk (a n)).1 (ha n)
  have h₁ : homMk (l n) ≫ homMk B = homMk (a n) ≫
      homMk ((coslice.leg c₀ (vertex n)).map r') := by
    refine (congrArg (· ≫ homMk B) (hl₀ n).symm).trans (homMk_square_of_edge_eq
      (G.homMk_component_naturality (coslice.leg c₀ (vertex n))) rfl rfl ?_ rfl)
    exact (hGH (vertex n)).trans (congrArg Edge.edge (hH n))
  have h₂ : homMk l₁ = homMk ((coslice.leg c₀ (vertex n)).map r') ≫ homMk b₀ :=
    hl₂.trans (homMk_comp_homMk_eq_comp_of_edge_eq (hleg r' n) (Edge.ofEq_edge _ _ _).symm
      rfl rfl rfl)
  refine (cancel_epi (homMk (a n))).1 (Eq.trans ?_ (hl n))
  refine (congrArg (homMk (a n) ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ homMk b₀) h₁.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (homMk (l n) ≫ ·) ?_))))
  rw [hb₀, IsIso.hom_inv_id_assoc]

/-- **Categorical equivalences reflect colimits of sequences.** -/
theorem of_map {U V : QCat.{u}} {F : U ⟶ V} (hF : QCat.IsCategoricalEquivalence F)
    {x : ℕ → U.obj _⦋0⦌} {f : ∀ n, Edge (x n) (x (n + 1))} {z : U.obj _⦋0⦌}
    {l : ∀ n, Edge (x n) z}
    (h : IsSequentialColimit (fun n ↦ (f n).map F.hom) fun n ↦ (l n).map F.hom) :
    IsSequentialColimit f l := by
  obtain ⟨p', c, hc, hp', hcl⟩ := h
  obtain ⟨p, hp⟩ := exists_diagram f
  obtain rfl := eq_app_vertex hp
  obtain rfl : (fun n ↦ (succEdge n).map p) = f := funext fun n ↦ Edge.ext (hp n)
  obtain rfl : p ≫ F.hom = p' := infiniteSpine.hom_ext fun n ↦ by
    rw [edge_comp, edge_comp, hp']
    rfl
  obtain ⟨d, hd, hd'⟩ := hF.exists_isColimit p ⟨c, hc⟩
  have := hF.isFullyFaithful
  obtain ⟨η⟩ := hd'.nonempty_edge c
  have hu := hd'.isEquivalence hc η |>.map (coslice.π _)
  have hπ : (coslice.π _).app _ ((coslice.map (𝟙 _) F.hom (Category.id_comp _)).app _ d) =
      F.hom.app _ ((coslice.π p).app _ d) := by
    rw [← (coslice.leg _ (vertex 0)).tgt_eq, coslice.leg_map_edge, Edge.tgt_eq]
  have hz : (coslice.π _).app _ c = F.hom.app _ z := by
    obtain ⟨l₀, hl₀, -⟩ := hcl 0
    rw [← (coslice.leg _ (vertex 0)).tgt_eq, ← hl₀, Edge.tgt_eq]
  let u : Edge (F.hom.app _ ((coslice.π p).app _ d)) (F.hom.app _ z) :=
    (η.map (coslice.π _)).ofEq hπ hz
  obtain ⟨φ, hφ⟩ := (mapHomotopyCategory F.hom).map_surjective
    (X := HomotopyCategory.mk ((coslice.π p).app _ d)) (Y := HomotopyCategory.mk z) (homMk u)
  obtain ⟨v, rfl⟩ := homMk_surjective φ
  replace hφ : homMk (v.map F.hom) = homMk u :=
    (mapHomotopyCategory_map_homMk F.hom v).symm.trans hφ
  have hv : v.IsEquivalence := by
    refine (hF.isEquivalence_map_iff v).1 ?_
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, hφ,
      ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    exact (Edge.isEquivalence_ofEq_iff hπ hz).2 hu
  refine hd.isSequentialColimit.of_isEquivalence (fun _ ↦ .id _)
    (fun _ ↦ Edge.isEquivalence_id _) v hv (fun n ↦ ?_) fun n ↦ ?_
  · rw [homMk_id, homMk_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [homMk_id]
    refine Eq.trans ?_ (Category.id_comp _).symm
    apply (mapHomotopyCategory F.hom).map_injective
    obtain ⟨l₀, hl₀, hl₀'⟩ := hcl n
    refine (Functor.map_comp _ _ _).trans (Eq.trans ?_ (hl₀'.trans
      (mapHomotopyCategory_map_homMk F.hom (l n)).symm))
    refine Eq.trans (congrArg₂ (· ≫ ·) (mapHomotopyCategory_map_homMk F.hom _)
      ((mapHomotopyCategory_map_homMk F.hom v).trans hφ)) ?_
    exact homMk_comp_eq_of_edge_eq
      (homMk_comp_homMk (coslice.legCompStruct η (vertex n))) (coslice.leg_map_edge _ _ _ _)
      (Edge.ofEq_edge _ hπ hz).symm hl₀.symm

end IsSequentialColimit

end SSet
