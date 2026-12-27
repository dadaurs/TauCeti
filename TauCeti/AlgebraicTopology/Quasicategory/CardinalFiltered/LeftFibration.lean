/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.InfiniteSpine
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice

/-!
# Limits of left fibrations between filtered simplicial sets

Let `K` be a `κ`-filtered simplicial set, for a regular cardinal `κ`. Diagrams of left fibrations
over `K` of size less than `κ` have filtered limits as soon as their terms are filtered: this is
the form taken, before passing to colimits, by the commutation of `κ`-filtered colimits of spaces
with `κ`-small limits. Two shapes of diagrams are considered, from which the general case is
assembled cell by cell.

* **Families.** Given a left fibration `W ⟶ K`, fewer than `κ` left fibrations `A i ⟶ B i ⟶ K`, and
  maps `W ⟶ B i` over `K`, the limit of `W ⟶ B i ⟵ A i` is `μ`-filtered if `W`, the `A i` and the
  `B i` are, for a regular `μ ≤ κ` (`SSet.IsCardinalFiltered.of_leftFibration_family`). A cocone in
  the limit is obtained from cocones in the `A i` by transporting them along an edge of `W`: for one
  index such an edge exists since `B i` is filtered, and for all indices at once since the coslices
  of `W` are `κ`-filtered.
* **Towers.** If `κ` is uncountable, the limit of a tower `⋯ ⟶ W 1 ⟶ W 0 ⟶ K` of left fibrations is
  `μ`-filtered if every `W n` is (`SSet.IsCardinalFiltered.of_leftFibration_tower`). A sequence of
  vertices `w n` with edges `w n ⟶ p (w (n + 1))` is an infinite spine in `W 0`, and a cocone on
  this countable diagram moves the `w n` to a compatible sequence.

## Main results

* `SSet.LeftFibration.exists_edge_lift`, `SSet.LeftFibration.nonempty_edge_of_map_eq`: left
  fibrations lift edges with prescribed source, and two lifts of an edge are connected.
* `SSet.LeftFibration.exists_forall_exists_app_eq`, `SSet.LeftFibration.exists_compatible_sequence`:
  existence of vertices in the limits.
* `SSet.IsCardinalFiltered.of_leftFibration_family`,
  `SSet.IsCardinalFiltered.of_leftFibration_tower`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.3.3.3 and Lemma 5.3.3.2.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe w u

namespace SSet

variable {K : SSet.{u}} {κ μ : Cardinal.{w}}

namespace LeftFibration

variable {X Y Z : SSet.{u}}

/-- Every edge `x ⟶ y` is a vertex of the coslice under `x` lying over `y`. -/
lemma _root_.SSet.coslice.exists_π_app_eq {x y : X _⦋0⦌} (e : X.Edge x y) :
    ∃ c : (coslice (const x : Δ[0] ⟶ X)) _⦋0⦌, (coslice.π _).app _ c = y :=
  ⟨coslice.objEquiv.symm ⟨((join.coneEdgeEquiv _ _).symm e).val,
      ((join.coneEdgeEquiv _ _).symm e).property.1⟩, by
    rw [coslice.π_app, Equiv.apply_symm_apply, ((join.coneEdgeEquiv _ _).symm e).property.2,
      yonedaEquiv_const]⟩

/-- The image of a vertex under a map of coslices lies over the image of its projection. -/
lemma _root_.SSet.coslice.π_app_map_app {A B : SSet.{u}} {p : A ⟶ X} {q : B ⟶ Y} (i : B ⟶ A)
    (g : X ⟶ Y) (h : i ≫ p ≫ g = q) (c : (coslice p) _⦋0⦌) :
    (coslice.π q).app _ ((coslice.map i g h).app _ c) = g.app _ ((coslice.π p).app _ c) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← NatTrans.comp_app, coslice.map_π]

/-- A left fibration lifts edges with prescribed source. -/
lemma exists_edge_lift (p : X ⟶ Y) [LeftFibration p] {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (e : Y.Edge (p.app _ x) y) :
    ∃ x', p.app _ x' = y ∧ ∃ e' : X.Edge x x', p.app _ e'.edge = e.edge := by
  have hδ : leftAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
    rw [CosimplicialObject.δ, SimplexCategory.δ_one_eq_const]
    exact leftAnodyneExtensions_zero.{u} 0
  have := hδ.hasLiftingProperty p
  have sq : CommSq (yonedaEquiv.symm x) (stdSimplex.{u}.δ (1 : Fin 2)) p
      (yonedaEquiv.symm e.edge) :=
    ⟨by rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]⟩
  obtain ⟨g, hg⟩ := yonedaEquiv.symm.surjective sq.lift
  have h₁ : X.δ 1 g = x := yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hg, sq.fac_left])
  have h₂ : p.app _ g = e.edge := yonedaEquiv.symm.injective (by
    rw [← yonedaEquiv_symm_comp, hg, sq.fac_right])
  refine ⟨X.δ 0 g, ?_, .mk g h₁ rfl, h₂⟩
  rw [← e.tgt_eq, ← h₂]
  exact NatTrans.naturality_apply p _ g

/-- Two lifts of an edge along a left fibration, with the same source, are connected by an edge.
Here edges out of a vertex `x` are vertices of the coslice under `x`. -/
lemma nonempty_edge_of_map_eq (p : X ⟶ Y) [LeftFibration p] {x : Δ[0] ⟶ X} {y : Δ[0] ⟶ Y}
    (h : 𝟙 Δ[0] ≫ x ≫ p = y) {c c' : (coslice x) _⦋0⦌}
    (hc : (coslice.map (𝟙 _) p h).app _ c = (coslice.map (𝟙 _) p h).app _ c') :
    Nonempty (X.Edge ((coslice.π x).app _ c) ((coslice.π x).app _ c')) := by
  obtain ⟨e, -⟩ := exists_edge_map_eq_of_rlp_monomorphisms
    (coslice.rlp_map_of_leftFibration p x h) (x₀ := c) (x₁ := c') ((Edge.id _).ofEq rfl hc)
  exact ⟨e.map (coslice.π x)⟩

end LeftFibration

section family

variable [Fact κ.IsRegular] [K.IsCardinalFiltered κ] {W : SSet.{u}} (v : W ⟶ K) [LeftFibration v]

include v in
/-- The coslices of the total space of a left fibration over a `κ`-filtered simplicial set under its
vertices are `κ`-filtered. -/
lemma LeftFibration.isCardinalFiltered_coslice_const (w : W _⦋0⦌) :
    (coslice (const w : Δ[0] ⟶ W)).IsCardinalFiltered κ := by
  have := IsCardinalFiltered.coslice (hasCardinalLT_of_finite _ κ
    (Fact.out : κ.IsRegular).aleph0_le) (const (v.app _ w) : Δ[0] ⟶ K)
  exact .of_rlp_monomorphisms
    (coslice.rlp_map_of_leftFibration v (const w) (y := const (v.app _ w)) (by simp))

/-- Let `W` be a left fibration over a `κ`-filtered simplicial set `K`, and for fewer than `κ`
indices `i` let `B i` be a filtered left fibration over `K`, let `A i ⟶ B i` be a left fibration
with `A i` nonempty and let `W ⟶ B i` be a map over `K`. Then some vertex of `W` has, for all `i`
at once, an image in `B i` that lifts to `A i`. -/
lemma LeftFibration.exists_forall_exists_app_eq {I : Type u} (hI : HasCardinalLT I κ)
    {A B : I → SSet.{u}} (t : ∀ i, B i ⟶ K) [∀ i, LeftFibration (t i)] (r : ∀ i, W ⟶ B i)
    (hr : ∀ i, r i ≫ t i = v) (a : ∀ i, A i ⟶ B i) [∀ i, LeftFibration (a i)]
    [∀ i, (B i).IsCardinalFiltered μ] (hμ : Cardinal.aleph0 ≤ μ) [∀ i, Nonempty (A i _⦋0⦌)]
    (w : W _⦋0⦌) : ∃ w' : W _⦋0⦌, ∀ i, ∃ x, (a i).app _ x = (r i).app _ w' := by
  -- First find, for each `i`, an edge `ω : w ⟶ w₁` such that the image of `w₁` lifts to `A i`.
  have h (i : I) : ∃ (ω : (coslice (const w : Δ[0] ⟶ W)) _⦋0⦌) (x : A i _⦋0⦌),
      (a i).app _ x = (r i).app _ ((coslice.π _).app _ ω) := by
    obtain ⟨α⟩ : Nonempty (A i _⦋0⦌) := inferInstance
    obtain ⟨c, hc⟩ := IsCardinalFiltered.exists_edge (K := B i) (κ := μ) (ι := ULift.{u} Bool)
      (hasCardinalLT_of_finite _ μ hμ)
      fun j ↦ if j.down then (r i).app _ w else (a i).app _ α
    obtain ⟨f⟩ := hc ⟨true⟩
    obtain ⟨g⟩ := hc ⟨false⟩
    simp only [↓reduceIte, Bool.false_eq_true] at f g
    obtain ⟨α', rfl, -⟩ := exists_edge_lift (a i) g
    obtain ⟨φ, hφ⟩ := coslice.exists_π_app_eq f
    have hv : (t i).app _ ((r i).app _ w) = v.app _ w := by
      rw [← hr i, NatTrans.comp_app, ConcreteCategory.comp_apply]
    have ht : 𝟙 Δ[0] ≫ const ((r i).app _ w) ≫ t i = const (v.app _ w) := by
      rw [Category.id_comp, const_comp, hv]
    obtain ⟨ω, hω⟩ := exists_app_eq_of_rlp
      (coslice.rlp_map_of_leftFibration v (const w) (y := const (v.app _ w)) (by simp))
      ((coslice.map (𝟙 _) (t i) ht).app _ φ)
    have hrw : 𝟙 Δ[0] ≫ const w ≫ r i = const ((r i).app _ w) := by simp
    obtain ⟨e⟩ := nonempty_edge_of_map_eq (t i) ht (c := φ)
      (c' := (coslice.map (𝟙 _) (r i) hrw).app _ ω) (by
        rw [← hω, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coslice.map_comp]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (coslice.map_eq_map (Category.comp_id _).symm (hr i).symm _ _) _) ω)
    rw [coslice.π_app_map_app, hφ] at e
    obtain ⟨x, hx, -⟩ := exists_edge_lift (a i) e
    exact ⟨ω, x, hx⟩
  choose ω x hx using h
  -- Then choose a common target of these edges under `w`.
  have := isCardinalFiltered_coslice_const v (κ := κ) w
  obtain ⟨z, hz⟩ := IsCardinalFiltered.exists_edge hI ω
  refine ⟨(coslice.π _).app _ z, fun i ↦ ?_⟩
  obtain ⟨y, hy, -⟩ := exists_edge_lift (a i) (x := x i)
    ((((hz i).some.map (coslice.π _)).map (r i)).ofEq (hx i).symm rfl)
  exact ⟨y, hy⟩

/-- **Limits of filtered left fibrations.** Let `W` be a left fibration over a `κ`-filtered
simplicial set `K`, and for fewer than `κ` indices `i` let `A i ⟶ B i` and `B i ⟶ K` be left
fibrations and `W ⟶ B i` a map over `K`. If `W`, the `A i` and the `B i` are `μ`-filtered for some
regular `μ ≤ κ`, then so is the limit `P` of the diagram formed by the maps `W ⟶ B i` and
`A i ⟶ B i`. -/
theorem IsCardinalFiltered.of_leftFibration_family [Fact μ.IsRegular] (hμ : μ ≤ κ) {I : Type u}
    (hI : HasCardinalLT I κ) {A B : I → SSet.{u}} (t : ∀ i, B i ⟶ K) [∀ i, LeftFibration (t i)]
    (r : ∀ i, W ⟶ B i) (hr : ∀ i, r i ≫ t i = v) (a : ∀ i, A i ⟶ B i) [∀ i, LeftFibration (a i)]
    [W.IsCardinalFiltered μ] [∀ i, (B i).IsCardinalFiltered μ] [∀ i, (A i).IsCardinalFiltered μ]
    {P : SSet.{u}} (pW : P ⟶ W) (pA : ∀ i, P ⟶ A i) (hp : ∀ i, pA i ≫ a i = pW ≫ r i)
    (hext : ∀ {X : SSet.{u}} {f g : X ⟶ P}, f ≫ pW = g ≫ pW → (∀ i, f ≫ pA i = g ≫ pA i) → f = g)
    (hglue : ∀ {X : SSet.{u}} (x : X ⟶ W) (y : ∀ i, X ⟶ A i), (∀ i, y i ≫ a i = x ≫ r i) →
      ∃ f : X ⟶ P, f ≫ pW = x ∧ ∀ i, f ≫ pA i = y i) : P.IsCardinalFiltered μ where
  exists_join_extension S hS f := by
    have hμ₀ : μ ≠ 0 := (Fact.out : μ.IsRegular).pos.ne'
    have h₁ : 𝟙 S ≫ (f ≫ pW) ≫ v = f ≫ pW ≫ v := by simp
    have h₂ (i : I) : 𝟙 S ≫ (f ≫ pW ≫ r i) ≫ t i = f ≫ pW ≫ v := by simp [hr]
    have h₃ (i : I) : 𝟙 S ≫ (f ≫ pW) ≫ r i = f ≫ pW ≫ r i := by simp
    have h₄ (i : I) : 𝟙 S ≫ (f ≫ pA i) ≫ a i = f ≫ pW ≫ r i := by simp [hp]
    have := IsCardinalFiltered.coslice (hS.of_le hμ) (f ≫ pW ≫ v)
    have := IsCardinalFiltered.coslice hS (f ≫ pW)
    have (i : I) := IsCardinalFiltered.coslice hS (f ≫ pA i)
    have (i : I) := IsCardinalFiltered.coslice hS (f ≫ pW ≫ r i)
    have (i : I) : Nonempty ((SSet.coslice (f ≫ pA i)) _⦋0⦌) := nonempty (κ := μ) hμ₀
    obtain ⟨w⟩ : Nonempty ((SSet.coslice (f ≫ pW)) _⦋0⦌) := nonempty (κ := μ) hμ₀
    -- Cocones under the diagrams in `W` and the `A i` that agree in the `B i`.
    obtain ⟨w', hw'⟩ := LeftFibration.exists_forall_exists_app_eq (κ := κ) (μ := μ)
      (coslice.map (𝟙 S) v h₁) hI (fun i ↦ coslice.map (𝟙 S) (t i) (h₂ i))
      (fun i ↦ coslice.map (𝟙 S) (r i) (h₃ i))
      (fun i ↦ coslice.map_comp_map_eq _ _ (Category.comp_id _) (hr i) _)
      (fun i ↦ coslice.map (𝟙 S) (a i) (h₄ i)) (Fact.out : μ.IsRegular).aleph0_le w
    choose x hx using hw'
    obtain ⟨F, hF, hF'⟩ := hglue (coslice.objEquiv w').val (fun i ↦ (coslice.objEquiv (x i)).val)
      fun i ↦ by
        have h := congrArg (fun c ↦ (coslice.objEquiv c).val) (hx i)
        dsimp only at h
        rwa [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, join.map_id,
          Category.id_comp, Category.id_comp] at h
    refine ⟨F, hext ?_ fun i ↦ ?_⟩
    · rw [Category.assoc, hF, (coslice.objEquiv w').property]
    · rw [Category.assoc, hF', (coslice.objEquiv (x i)).property]

end family

section tower

/-- Two successive maps of coslices act on simplices as the map of coslices induced by the
composites. -/
private lemma coslice_map_app_map_app {A B D X Y Z : SSet.{u}} {p : A ⟶ X} {q : B ⟶ Y} {r : D ⟶ Z}
    {i : B ⟶ A} {g : X ⟶ Y} (h : i ≫ p ≫ g = q) {i' : D ⟶ B} {g' : Y ⟶ Z} (h' : i' ≫ q ≫ g' = r)
    {j : D ⟶ A} {k : X ⟶ Z} (hj : i' ≫ i = j) (hk : g ≫ g' = k) (hjk : j ≫ p ≫ k = r)
    (c : (coslice p) _⦋0⦌) :
    (coslice.map i' g' h').app _ ((coslice.map i g h).app _ c) = (coslice.map j k hjk).app _ c := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (coslice.map_comp_map_eq h h' hj hk hjk) _) c

/-- Left fibrations lift chains of edges with prescribed source. -/
private lemma LeftFibration.exists_chain_lift {X Y : SSet.{u}} (p : X ⟶ Y) [LeftFibration p]
    {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (e : Relation.ReflTransGen (fun a b ↦ Nonempty (Y.Edge a b)) (p.app _ x) y) :
    ∃ x', p.app _ x' = y ∧ Relation.ReflTransGen (fun a b ↦ Nonempty (X.Edge a b)) x x' := by
  induction e with
  | refl => exact ⟨x, rfl, .refl⟩
  | tail _ h ih =>
    obtain ⟨x', rfl, hx'⟩ := ih
    obtain ⟨x'', hx'', h'⟩ := exists_edge_lift p h.some
    exact ⟨x'', hx'', hx'.tail ⟨h'.choose⟩⟩

variable [Fact κ.IsRegular] [K.IsCardinalFiltered κ] {W : ℕ → SSet.{u}} (v : W 0 ⟶ K)
  [LeftFibration v] (p : ∀ n, W (n + 1) ⟶ W n) [∀ n, LeftFibration (p n)]

/-- The composite `W n ⟶ W 0` of a tower. -/
private def towerπ : ∀ n, W n ⟶ W 0
  | 0 => 𝟙 _
  | n + 1 => p n ≫ towerπ n

private instance leftFibration_towerπ : ∀ n, LeftFibration (towerπ p n)
  | 0 => inferInstanceAs (LeftFibration (𝟙 _))
  | n + 1 => have := leftFibration_towerπ n; inferInstanceAs (LeftFibration (p n ≫ towerπ p n))

omit [Fact κ.IsRegular] in
include v in
/-- A tower of left fibrations between nonempty filtered simplicial sets, over a `κ`-filtered
simplicial set with `κ` uncountable, has a compatible sequence of vertices. -/
lemma LeftFibration.exists_compatible_sequence [∀ n, (W n).IsCardinalFiltered μ]
    (hμ : Cardinal.aleph0 ≤ μ) (hκ : Cardinal.aleph0 < κ) :
    ∃ x : ∀ n, W n _⦋0⦌, ∀ n, (p n).app _ (x (n + 1)) = x n := by
  have hμ₀ : μ ≠ 0 := (Cardinal.aleph0_pos.trans_le hμ).ne'
  -- Edges `w n ⟶ p (w (n + 1))`, forming an infinite spine in `W 0`.
  have hs (n : ℕ) (w : W n _⦋0⦌) :
      ∃ w' : W (n + 1) _⦋0⦌, Nonempty ((W n).Edge w ((p n).app _ w')) := by
    obtain ⟨β⟩ : Nonempty (W (n + 1) _⦋0⦌) := IsCardinalFiltered.nonempty (κ := μ) hμ₀
    obtain ⟨c, hc⟩ := IsCardinalFiltered.exists_edge (K := W n) (κ := μ) (ι := ULift.{u} Bool)
      (hasCardinalLT_of_finite _ μ hμ) fun j ↦ if j.down then w else (p n).app _ β
    obtain ⟨f⟩ := hc ⟨true⟩
    obtain ⟨g⟩ := hc ⟨false⟩
    simp only [↓reduceIte, Bool.false_eq_true] at f g
    obtain ⟨w', rfl, -⟩ := exists_edge_lift (p n) g
    exact ⟨w', ⟨f⟩⟩
  choose s hs using hs
  obtain ⟨w₀⟩ : Nonempty (W 0 _⦋0⦌) := IsCardinalFiltered.nonempty (κ := μ) hμ₀
  let w (n : ℕ) : W n _⦋0⦌ := Nat.rec w₀ (fun n w ↦ s n w) n
  let b (n : ℕ) : Δ[0] ⟶ W n := const (w n)
  let e (n : ℕ) : join (Δ[0] : SSet.{u}) Δ[0] ⟶ W n :=
    ((join.coneEdgeEquiv _ _).symm (hs n (w n)).some).val
  have he₀ (n : ℕ) : join.inl _ _ ≫ e n = b n :=
    ((join.coneEdgeEquiv _ _).symm (hs n (w n)).some).property.1
  have he₁ (n : ℕ) : join.inr _ _ ≫ e n = b (n + 1) ≫ p n :=
    ((join.coneEdgeEquiv _ _).symm (hs n (w n)).some).property.2.trans (const_comp _ _).symm
  let σ : infiniteSpine ⟶ W 0 := infiniteSpine.desc (fun n ↦ e n ≫ towerπ p n) fun n ↦ by
    rw [reassoc_of% he₁, reassoc_of% he₀, towerπ]
  have hσ (n : ℕ) : infiniteSpine.edge n ≫ σ = e n ≫ towerπ p n := infiniteSpine.edge_desc _ _ n
  -- This spine has a cocone `φ`, since its image in `K` does and its first vertex is initial.
  obtain ⟨φ⟩ : Nonempty ((coslice σ) _⦋0⦌) := by
    obtain ⟨c⟩ := isCardinalFiltered_iff_forall_nonempty_coslice.1 ‹K.IsCardinalFiltered κ›
      (infiniteSpine.hasCardinalLT_N hκ) (σ ≫ v)
    have h : (monomorphisms SSet.{u}).rlp
        (coslice.map (𝟙 _) v (Category.id_comp _) : coslice σ ⟶ coslice (σ ≫ v)) :=
        fun _ _ i hi ↦ by
      have : Mono i := hi
      have := (join.leftAnodyneExtensions_map_id i (leftAnodyneExtensions_le_anodyneExtensions _
        infiniteSpine.leftAnodyneExtensions_inl_edge_zero)).hasLiftingProperty v
      exact (coslice.forall_hasLiftingProperty_map_id_iff i v).2 this σ
    exact ⟨(exists_app_eq_of_rlp h c).choose⟩
  -- Lift the restrictions of `φ` to the vertices and the edges of the spine.
  have h₀ (n : ℕ) : (join.inl _ _ ≫ infiniteSpine.edge n) ≫ σ ≫ 𝟙 _ = b n ≫ towerπ p n := by
    rw [Category.comp_id, Category.assoc, hσ, reassoc_of% he₀]
  have h₁ (n : ℕ) : infiniteSpine.edge n ≫ σ ≫ 𝟙 _ = e n ≫ towerπ p n := by
    rw [Category.comp_id, hσ]
  have hξ (n : ℕ) : ∃ ξ : (coslice (b n)) _⦋0⦌,
      (coslice.map (𝟙 _) (towerπ p n) (Category.id_comp _)).app _ ξ =
        (coslice.map _ (𝟙 _) (h₀ n)).app _ φ :=
    exists_app_eq_of_rlp (coslice.rlp_map_of_leftFibration (towerπ p n) (b n) _) _
  have hψ (n : ℕ) : ∃ ψ : (coslice (e n)) _⦋0⦌,
      (coslice.map (𝟙 _) (towerπ p n) (Category.id_comp _)).app _ ψ =
        (coslice.map _ (𝟙 _) (h₁ n)).app _ φ := by
    refine exists_app_eq_of_rlp (fun _ _ i hi ↦ ?_) _
    have : Mono i := hi
    have := (join.leftAnodyneExtensions_map_id i (leftAnodyneExtensions_le_anodyneExtensions _
      (join.leftAnodyneExtensions_inl (Δ[0] : SSet.{u})))).hasLiftingProperty (towerπ p n)
    exact (coslice.forall_hasLiftingProperty_map_id_iff i (towerπ p n)).2 this (e n)
  choose ξ hξ using hξ
  choose ψ hψ using hψ
  -- The cone points over the edge `w n ⟶ p (w (n + 1))` and over its two vertices are connected.
  have E₁ (n : ℕ) :
      Nonempty ((W n).Edge ((coslice.π _).app _ (ψ n)) ((coslice.π _).app _ (ξ n))) := by
    have h₂ : join.inl _ _ ≫ e n ≫ 𝟙 _ = b n := by rw [Category.comp_id, he₀]
    have h₃ : join.inl _ _ ≫ (e n ≫ towerπ p n) ≫ 𝟙 _ = b n ≫ towerπ p n := by
      rw [Category.comp_id, reassoc_of% he₀]
    have := nonempty_edge_of_map_eq (towerπ p n) (x := b n) (Category.id_comp _)
      (c := (coslice.map _ (𝟙 _) h₂).app _ (ψ n)) (c' := ξ n) (by
        rw [hξ, coslice_map_app_map_app _ _ (Category.id_comp _) (Category.id_comp _)
          (by rw [reassoc_of% he₀])]
        refine (coslice_map_app_map_app (Category.id_comp _) h₃ (Category.comp_id _)
          (Category.comp_id _) _ _).symm.trans ?_
        rw [hψ]
        exact coslice_map_app_map_app _ _ rfl (Category.comp_id _) _ _)
    rwa [coslice.π_app_map_app] at this
  have E₂ (n : ℕ) : Nonempty ((W n).Edge ((p n).app _ ((coslice.π _).app _ (ξ (n + 1))))
      ((coslice.π _).app _ (ψ n))) := by
    have h₂ : join.inr _ _ ≫ e n ≫ 𝟙 _ = b (n + 1) ≫ p n := by rw [Category.comp_id, he₁]
    have h₃ : join.inr _ _ ≫ (e n ≫ towerπ p n) ≫ 𝟙 _ = b (n + 1) ≫ towerπ p (n + 1) := by
      rw [Category.comp_id, reassoc_of% he₁, towerπ]
    have h₄ : 𝟙 _ ≫ (b (n + 1) ≫ p n) ≫ towerπ p n = b (n + 1) ≫ towerπ p (n + 1) := by
      rw [Category.id_comp, Category.assoc, towerπ]
    have := nonempty_edge_of_map_eq (towerπ p n) h₄
      (c := (coslice.map (𝟙 _) (p n) (Category.id_comp _)).app _ (ξ (n + 1)))
      (c' := (coslice.map _ (𝟙 _) h₂).app _ (ψ n)) (by
        refine ((coslice_map_app_map_app _ _ (Category.id_comp _) rfl _ _).trans
          (hξ (n + 1))).trans ?_
        rw [coslice_map_app_map_app _ _ (Category.id_comp _) (Category.id_comp _)
          (by rw [reassoc_of% he₁, towerπ])]
        refine Eq.trans ?_ (coslice_map_app_map_app (Category.id_comp _) h₃ (Category.comp_id _)
          (Category.comp_id _) _ _)
        rw [hψ]
        exact (coslice_map_app_map_app _ _ (infiniteSpine.inr_edge n) (Category.comp_id _)
          (h₀ (n + 1)) _).symm)
    rwa [coslice.π_app_map_app, coslice.π_app_map_app] at this
  -- Correct the cone points one at a time by lifting chains of edges.
  have hx (n : ℕ) (x : {x : W n _⦋0⦌ // Relation.ReflTransGen (fun a b ↦ Nonempty ((W n).Edge a b))
      ((coslice.π _).app _ (ξ n)) x}) : ∃ x' : {x : W (n + 1) _⦋0⦌ // Relation.ReflTransGen
        (fun a b ↦ Nonempty ((W (n + 1)).Edge a b)) ((coslice.π _).app _ (ξ (n + 1))) x},
      (p n).app _ x'.val = x.val := by
    obtain ⟨x', hx', h⟩ := exists_chain_lift (p n) (((x.property.head (E₁ n)).head (E₂ n)))
    exact ⟨⟨x', h⟩, hx'⟩
  choose g hg using hx
  let x (n : ℕ) := Nat.rec (motive := fun n ↦ {x : W n _⦋0⦌ // Relation.ReflTransGen
    (fun a b ↦ Nonempty ((W n).Edge a b)) ((coslice.π _).app _ (ξ n)) x}) ⟨_, .refl⟩ g n
  exact ⟨fun n ↦ (x n).val, fun n ↦ hg n (x n)⟩

include v in
/-- **Sequential limits of filtered left fibrations.** Let `⋯ ⟶ W 1 ⟶ W 0` be a tower of left
fibrations with `W 0` a left fibration over a `κ`-filtered simplicial set, for `κ` uncountable. If
all `W n` are `μ`-filtered for a regular `μ ≤ κ`, then so is the limit `P` of the tower. -/
theorem IsCardinalFiltered.of_leftFibration_tower [Fact μ.IsRegular] (hμ : μ ≤ κ)
    (hκ : Cardinal.aleph0 < κ) [∀ n, (W n).IsCardinalFiltered μ] {P : SSet.{u}} (q : ∀ n, P ⟶ W n)
    (hq : ∀ n, q (n + 1) ≫ p n = q n)
    (hext : ∀ {X : SSet.{u}} {f g : X ⟶ P}, (∀ n, f ≫ q n = g ≫ q n) → f = g)
    (hglue : ∀ {X : SSet.{u}} (x : ∀ n, X ⟶ W n), (∀ n, x (n + 1) ≫ p n = x n) →
      ∃ f : X ⟶ P, ∀ n, f ≫ q n = x n) : P.IsCardinalFiltered μ where
  exists_join_extension S hS f := by
    have (n : ℕ) := IsCardinalFiltered.coslice hS (f ≫ q n)
    have := IsCardinalFiltered.coslice (hS.of_le hμ) (f ≫ q 0 ≫ v)
    have h (n : ℕ) : 𝟙 S ≫ (f ≫ q (n + 1)) ≫ p n = f ≫ q n := by simp [hq]
    obtain ⟨x, hx⟩ := LeftFibration.exists_compatible_sequence (κ := κ) (μ := μ)
      (W := fun n ↦ SSet.coslice (f ≫ q n))
      (coslice.map (𝟙 S) v (by simp) : _ ⟶ SSet.coslice (f ≫ q 0 ≫ v))
      (fun n ↦ coslice.map (𝟙 S) (p n) (h n)) (Fact.out : μ.IsRegular).aleph0_le hκ
    obtain ⟨F, hF⟩ := hglue (fun n ↦ (coslice.objEquiv (x n)).val) fun n ↦ by
      have h := congrArg (fun c ↦ (coslice.objEquiv c).val) (hx n)
      dsimp only at h
      rwa [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp] at h
    exact ⟨F, hext fun n ↦ by rw [Category.assoc, hF, (coslice.objEquiv (x n)).property]⟩

end tower

end SSet
