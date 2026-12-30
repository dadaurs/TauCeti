/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalRestriction
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FunctorFibration

/-!
# Families of cones over Segal decompositions

We extend `SSet.markedFamily.rlp_restr_points` to functors `A × K ⟶ X`, where `K` contracts onto a
vertex `v₀` and `A` is an arbitrary simplicial set. If the fibre of `q` over each `f(a, v₀, z)` is
the product of the fibres over the `f(a, v i, z)`, then the functors which send all edges in the
direction of `K` to coCartesian edges are determined by their restrictions to the `A × {v i}`.
The functors may be required to send further edges to coCartesian edges.

## Main results

* `SSet.Edge.isCoCartesian_of_rlp`, `SSet.Edge.exists_lift_of_rlp`: edges lift along a trivial
  fibration, and all of them are coCartesian.
* `SSet.markedFamily.rlp_restr_whiskerLeft_points`: the restriction to the `A × {v i}` is a trivial
  fibration.

## References

* J. Lurie, *Higher Algebra*, Definition 2.0.0.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite

namespace SSet

/-- Every edge is coCartesian for a trivial fibration. -/
lemma Edge.isCoCartesian_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) {x y : X _⦋0⦌} (e : Edge x y) : e.IsCoCartesian p := by
  refine isCoCartesian_of_hornFilling_zero e p fun n σ₀ τ _ hτ ↦ ?_
  have := hp Λ[n + 2, 0].ι (.infer_property _)
  have sq : CommSq σ₀ Λ[n + 2, 0].ι p τ := ⟨hτ⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- Edges lift along a trivial fibration, with given source. -/
lemma Edge.exists_lift_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) {x : X _⦋0⦌} {y : Y _⦋0⦌} (e : Edge (p.app _ x) y) :
    ∃ (x' : X _⦋0⦌) (f : Edge x x'), p.app _ f.edge = e.edge := by
  let i : Δ[0] ⟶ Δ[1] := const (stdSimplex.obj₀Equiv.symm 0)
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
  have := hp i (.infer_property _)
  have sq : CommSq (const x) i p (yonedaEquiv.symm e.edge) := ⟨by
    rw [const_comp, const_comp]
    exact congrArg const e.yonedaEquiv_symm_edge_app_zero.symm⟩
  let l : Δ[1] ⟶ X := sq.lift
  let u : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 Δ[1])) (by ext a; fin_cases a; rfl) (by ext a; fin_cases a; rfl)
  have hl : l.app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
    have := congrArg yonedaEquiv sq.fac_left
    rwa [const_comp, yonedaEquiv_const, yonedaEquiv_const] at this
  refine ⟨_, Edge.mk (u.map l).edge ((u.map l).src_eq.trans hl) (u.map l).tgt_eq, ?_⟩
  refine (yonedaEquiv_comp (𝟙 _) (l ≫ p)).symm.trans ?_
  rw [Category.id_comp, sq.fac_right, Equiv.apply_symm_apply]

namespace markedFamily

open ihomFamily (ev)

variable {X B A K Z : SSet.{u}}

/-- The exchange of the factors of a product. -/
private def swap (A K Z : SSet.{u}) : K ⊗ (A ⊗ Z) ⟶ (A ⊗ K) ⊗ Z :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _) (fst _ _))
    (snd _ _ ≫ snd _ _)

private def swapInv (A K Z : SSet.{u}) : (A ⊗ K) ⊗ Z ⟶ K ⊗ (A ⊗ Z) :=
  CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _)
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _))

private lemma swapInv_swap (A K Z : SSet.{u}) : swapInv A K Z ≫ swap A K Z = 𝟙 _ := rfl

private lemma whiskerLeft_swap {U U' : SSet.{u}} (A K : SSet.{u}) (i : U ⟶ U') :
    K ◁ (A ◁ i) ≫ swap A K U' = swap A K U ≫ (A ⊗ K) ◁ i := rfl

private lemma whiskerRight_swap {D K : SSet.{u}} (A Z : SSet.{u}) (j : D ⟶ K) :
    j ▷ (A ⊗ Z) ≫ swap A K Z = swap A D Z ≫ (A ◁ j) ▷ Z := rfl

private lemma whiskerLeft_swapInv {U U' : SSet.{u}} (A K : SSet.{u}) (i : U ⟶ U') :
    (A ⊗ K) ◁ i ≫ swapInv A K U' = swapInv A K U ≫ K ◁ (A ◁ i) := rfl

private lemma whiskerRight_swapInv {D K : SSet.{u}} (A Z : SSet.{u}) (j : D ⟶ K) :
    (A ◁ j) ▷ Z ≫ swapInv A K Z = swapInv A D Z ≫ j ▷ (A ⊗ Z) := rfl

private lemma mono_whiskerLeft {U U' : SSet.{u}} (A : SSet.{u}) (i : U ⟶ U') [Mono i] :
    Mono (A ◁ i) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((A ◁ i).app n) := by
    rw [mono_iff_injective]
    intro x y (h : ((x.1, i.app n x.2) : A.obj n × U'.obj n) = (y.1, i.app n y.2))
    exact Prod.ext (Prod.mk.inj h).1
      ((mono_iff_injective (i.app n)).1 inferInstance (Prod.mk.inj h).2)
  exact NatTrans.mono_of_mono_app _

section

variable {q : X ⟶ B} {K' : SSet.{u}} {f : K ⊗ Z ⟶ B} {M : Set (K _⦋1⦌)} {M' : Set (K' _⦋1⦌)}

private lemma whiskerLeft_comp_restr_ev {U : SSet.{u}} (j : K' ⟶ K)
    (hj : ∀ e ∈ M', j.app _ e ∈ M) (b : U ⟶ markedFamily q f M) :
    K' ◁ (b ≫ restr q j rfl hj ≫ ι q (j ▷ Z ≫ f) M') ≫ ev q _ =
      j ▷ U ≫ K ◁ (b ≫ ι q f M) ≫ ev q f := by
  rw [restr_ι, ← Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc]

private lemma map_map_evalAt_edge {U : SSet.{u}} (b : U ⟶ markedFamily q f M) {x x' : U _⦋0⦌}
    (φ : Edge x x') (k : K _⦋0⦌) : ((φ.map b).map (ι q f M ≫ ihomFamily.evalAt q f k)).edge =
      (K ◁ (b ≫ ι q f M) ≫ ev q f).app _ ((Edge.id k).edge, φ.edge) := by
  rw [ihomFamily.evalAt_eq]
  exact congrArg ((ev q f).app _) (lift_const_id_app_one k _)

private lemma whiskerLeft_ev_comp {U : SSet.{u}} (b : U ⟶ markedFamily q f M) :
    (K ◁ (b ≫ ι q f M) ≫ ev q f) ≫ q = K ◁ (b ≫ ι q f M ≫ ihomFamily.π q f) ≫ f := by
  rw [Category.assoc, ihomFamily.ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc]

private lemma hom_ext' {U : SSet.{u}} {b b' : U ⟶ markedFamily q f M}
    (h : b ≫ ι q f M ≫ ihomFamily.π q f = b' ≫ ι q f M ≫ ihomFamily.π q f)
    (h' : K ◁ (b ≫ ι q f M) ≫ ev q f = K ◁ (b' ≫ ι q f M) ≫ ev q f) : b = b' := by
  rw [← cancel_mono (ι q f M)]
  exact ihomFamily.hom_ext (by simpa only [Category.assoc] using h) h'

end

variable {q : X ⟶ B} {f : (A ⊗ K) ⊗ Z ⟶ B} {J : Type u} {v : J → K _⦋0⦌}

/-- **Families of functors on a cone over a Segal decomposition.** Let `c` be a contraction of `K`
onto a vertex `v₀`, and let `e i : v₀ ⟶ v i` be edges such that `q` satisfies the Segal condition
along the edges `f(a, e i, z)`. Let `M` be a set of edges of `A × K` which contains the edges
`{a} × e`, and `M'` a set of edges of the simplicial set of the `A × {v i}` which are sent into `M`,
such that for every edge `(a, e)` in `M` with `e : k ⟶ k'` either `k' = v i` with `(a, i)` in `M'`,
or `(a, i)` is in `M'` for all `i`. Then restriction to the `A × {v i}` is a trivial fibration from
the functors which preserve the edges in `M` to those which preserve the edges in `M'`. -/
theorem rlp_restr_whiskerLeft_points [B.Quasicategory] [A.Quasicategory] [Z.Quasicategory]
    [CoCartesianFibration q] {v₀ : K _⦋0⦌} (c : K ⊗ Δ[1] ⟶ K) (hc₀ : ι₀ ≫ c = const v₀)
    (hc₁ : ι₁ ≫ c = 𝟙 _)
    (hc : CartesianMonoidalCategory.lift (const v₀) (𝟙 Δ[1]) ≫ c = const v₀)
    (hv : Function.Injective v) (e : ∀ i, Edge v₀ (v i))
    (h : ∀ (a : A _⦋0⦌) (z : Z _⦋0⦌), IsSegalAlong q fun i ↦
      (((Edge.id a).tensor (e i)).tensor (Edge.id z)).map f)
    {M : Set ((A ⊗ K : SSet) _⦋1⦌)}
    {M' : Set ((A ⊗ (Functor.const SimplexCategoryᵒᵖ).obj J : SSet) _⦋1⦌)}
    (hM : ∀ (a : A _⦋0⦌) ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), ((Edge.id a).tensor e).edge ∈ M)
    (hj : ∀ e ∈ M', (A ◁ points v).app _ e ∈ M)
    (hM' : ∀ ⦃a a' : A _⦋0⦌⦄ (g : Edge a a') ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'),
      (g.tensor e).edge ∈ M → (∃ i, k' = v i ∧ (g.edge, i) ∈ M') ∨ ∀ i, (g.edge, i) ∈ M') :
    (monomorphisms SSet.{u}).rlp (restr q (f := f) (A ◁ points v) rfl hj) := by
  intro U U' i hi
  refine ⟨fun {b b'} sq ↦ ?_⟩
  -- The functors on `A × K` over `Z` are functors on `K` with parameters in `A × Z`.
  let t := restr q (f := swap A K Z ≫ f) (points v) rfl (M := Set.univ) (M' := ∅) fun _ h ↦ h.elim
  have ht : (monomorphisms SSet.{u}).rlp t := rlp_restr_points c hc₀ hc₁ hc hv e fun z ↦ h z.1 z.2
  let D := (Functor.const SimplexCategoryᵒᵖ).obj J
  let g : (A ⊗ K) ⊗ U ⟶ X := (A ⊗ K) ◁ (b ≫ ι q f M) ≫ ev q f
  let g' : (A ⊗ D) ⊗ U' ⟶ X := (A ⊗ D) ◁ (b' ≫ ι q _ M') ≫ ev q _
  have hgg' : (A ◁ points v) ▷ U ≫ g = (A ⊗ D) ◁ i ≫ g' := by
    rw [← whiskerLeft_comp_restr_ev (A ◁ points v) hj b, reassoc_of% sq.w,
      MonoidalCategory.whiskerLeft_comp_assoc]
  let s : A ⊗ U ⟶ markedFamily q (swap A K Z ≫ f) Set.univ :=
    lift (A ◁ (b ≫ ι q f M ≫ ihomFamily.π q f)) (swap A K U ≫ g) (by
        rw [Category.assoc, whiskerLeft_ev_comp, ← reassoc_of% whiskerLeft_swap])
      fun w k k' e _ ↦ (isCoCartesian_of_app b w.2 ((Edge.id w.1).tensor e) (hM _ e)).of_edge_eq
        (congrArg (fun x ↦ g.app _ ((x, e.edge), (const w.2).app _ e.edge))
          (const_app_one w.1 e.edge).symm)
  let s' : A ⊗ U' ⟶ markedFamily q (points v ▷ (A ⊗ Z) ≫ swap A K Z ≫ f) ∅ :=
    lift (A ◁ (b' ≫ ι q _ M' ≫ ihomFamily.π q _)) (swap A D U' ≫ g') (by
        rw [Category.assoc, whiskerLeft_ev_comp, ← reassoc_of% whiskerLeft_swap,
          ← reassoc_of% whiskerRight_swap])
      fun _ _ _ _ h ↦ h.elim
  have hsπ : s ≫ ι q _ _ ≫ ihomFamily.π q _ = A ◁ (b ≫ ι q f M ≫ ihomFamily.π q f) := by
    rw [lift_ι_assoc, ihomFamily.lift_π]
  have hs'π : s' ≫ ι q _ _ ≫ ihomFamily.π q _ = A ◁ (b' ≫ ι q _ M' ≫ ihomFamily.π q _) := by
    rw [lift_ι_assoc, ihomFamily.lift_π]
  have hsv : K ◁ (s ≫ ι q _ _) ≫ ev q _ = swap A K U ≫ g := by
    rw [lift_ι, ihomFamily.whiskerLeft_lift_ev]
  have hs'v : D ◁ (s' ≫ ι q _ _) ≫ ev q _ = swap A D U' ≫ g' := by
    rw [lift_ι, ihomFamily.whiskerLeft_lift_ev]
  have htπ : t ≫ ι q _ _ ≫ ihomFamily.π q _ = ι q _ _ ≫ ihomFamily.π q _ := by
    rw [restr_ι_assoc, ihomFamily.restr_π]
  have hbπ : b ≫ ι q f M ≫ ihomFamily.π q f = i ≫ b' ≫ ι q _ M' ≫ ihomFamily.π q _ := by
    rw [← reassoc_of% sq.w, restr_ι_assoc, ihomFamily.restr_π]
  have sq' : CommSq s (A ◁ i) t s' := by
    refine ⟨hom_ext' ?_ ?_⟩
    · rw [Category.assoc, htπ, hsπ, Category.assoc, hs'π, hbπ, MonoidalCategory.whiskerLeft_comp]
    · rw [Category.assoc, whiskerLeft_comp_restr_ev, hsv, Category.assoc,
        MonoidalCategory.whiskerLeft_comp_assoc, hs'v, reassoc_of% whiskerLeft_swap, ← hgg',
        reassoc_of% whiskerRight_swap]
  have : Mono i := hi
  have := mono_whiskerLeft A i
  have := ht (A ◁ i) (.infer_property _)
  let l := sq'.lift
  let L : (A ⊗ K) ⊗ U' ⟶ X := swapInv A K U' ≫ K ◁ (l ≫ ι q _ _) ≫ ev q _
  have hlt : l ≫ t = s' := sq'.fac_right
  have hls : A ◁ i ≫ l = s := sq'.fac_left
  have hlπ : l ≫ ι q _ _ ≫ ihomFamily.π q _ = A ◁ (b' ≫ ι q _ M' ≫ ihomFamily.π q _) := by
    rw [← htπ, reassoc_of% hlt, hs'π]
  have hL : (A ◁ points v) ▷ U' ≫ L = g' := by
    rw [reassoc_of% whiskerRight_swapInv, 
      ← whiskerLeft_comp_restr_ev (M := Set.univ) (M' := ∅) (points v) fun _ h ↦ h.elim]
    have h₁ : l ≫ t ≫ ι q _ _ = s' ≫ ι q _ _ := by rw [reassoc_of% hlt]
    rw [h₁, hs'v, reassoc_of% swapInv_swap]
  have hLq : L ≫ q = (A ⊗ K) ◁ (b' ≫ ι q _ M' ≫ ihomFamily.π q _) ≫ f := by
    rw [Category.assoc, whiskerLeft_ev_comp, hlπ, reassoc_of% whiskerLeft_swap,
      reassoc_of% swapInv_swap]
  have hLM (w : U' _⦋0⦌) ⦃x x' : (A ⊗ K : SSet) _⦋0⦌⦄ (y : Edge x x') (hy : y.edge ∈ M) :
      (y.map (CartesianMonoidalCategory.lift (𝟙 _) (const w) ≫ L)).IsCoCartesian q := by
    obtain ⟨a, k⟩ := x
    obtain ⟨a', k'⟩ := x'
    let ga : Edge a a' := y.map (fst A K)
    let e' : Edge k k' := y.map (snd A K)
    -- The edges in the direction of `K` are sent to coCartesian edges.
    have hvert : (((Edge.id a).tensor e').map
        (CartesianMonoidalCategory.lift (𝟙 _) (const w) ≫ L)).IsCoCartesian q := by
      refine (isCoCartesian_of_app l (a, w) e' (Set.mem_univ _)).of_edge_eq ?_
      exact congrArg (fun x ↦ (ev q _).app _ (e'.edge, (l ≫ ι q _ _).app _
        (x, (const w).app _ e'.edge))) (const_app_one a e'.edge)
    have hg'L (i : J) (x : U' _⦋1⦌) : g'.app _ ((ga.edge, i), x) =
        L.app _ ((ga.edge, (Edge.id (v i)).edge), x) := by
      rw [← hL]
      exact congrArg (fun y ↦ L.app _ ((ga.edge, y), x))
        ((points_app v _ i).trans (const_app_one (W := K) (v i) e'.edge))
    -- Those in the direction of `A` at `v i` too, if they are marked.
    have hpt (i : J) (hi : (ga.edge, i) ∈ M') : ((ga.tensor (Edge.id (v i))).map
        (CartesianMonoidalCategory.lift (𝟙 _) (const w) ≫ L)).IsCoCartesian q := by
      refine (isCoCartesian_of_app b' w (ga.tensor (Edge.id (X := D) i)) hi).of_edge_eq ?_
      exact hg'L i _
    -- At an arbitrary vertex, this is detected on the `v i`.
    have hall (hi : ∀ i, (ga.edge, i) ∈ M') (m : K _⦋0⦌) : ((ga.tensor (Edge.id m)).map
        (CartesianMonoidalCategory.lift (𝟙 _) (const w) ≫ L)).IsCoCartesian q := by
      let φ := (ga.tensor (Edge.id w)).map l
      have hφ : φ.IsCoCartesian (ι q (swap A K Z ≫ f) Set.univ ≫ ihomFamily.π q _) := by
        have h₁ : (φ.map t).IsCoCartesian (ι q _ ∅ ≫ ihomFamily.π q _) := by
          refine (isCoCartesian_iff_forall_evalAt _).2 fun i ↦ ?_
          refine (hpt i (hi i)).of_edge_eq ?_
          refine .trans ?_ (map_map_evalAt_edge (l ≫ t) (ga.tensor (Edge.id w)) (X := X)
            (K := D) i).symm
          rw [hlt, hs'v]
          refine .trans ?_ (hg'L i (Edge.id w).edge).symm
          exact congrArg (fun y ↦ L.app _ ((ga.edge, (Edge.id (v i)).edge), y))
            (const_app_one w ga.edge)
        have h₂ := (Edge.isCoCartesian_of_rlp ht φ).comp h₁
        rwa [htπ] at h₂
      refine ((isCoCartesian_iff_forall_evalAt φ).1 hφ m).of_edge_eq ?_
      refine (map_map_evalAt_edge l (ga.tensor (Edge.id w)) m).trans ?_
      exact congrArg (fun y ↦ L.app _ ((ga.edge, (Edge.id m).edge), y))
        (const_app_one w ga.edge).symm
    have hcomp : ((ga.tensor (Edge.id k')).map
        (CartesianMonoidalCategory.lift (𝟙 _) (const w) ≫ L)).IsCoCartesian q := by
      obtain ⟨i, rfl, hi⟩ | hi := hM' ga e' hy
      · exact hpt i hi
      · exact hall hi k'
    exact (hvert.of_compStruct hcomp (((Edge.CompStruct.idComp ga).tensor
      (Edge.CompStruct.compId e')).map _)).of_edge_eq rfl
  let l' : U' ⟶ markedFamily q f M := lift (b' ≫ ι q _ M' ≫ ihomFamily.π q _) L hLq hLM
  have hl'π : l' ≫ ι q f M ≫ ihomFamily.π q f = b' ≫ ι q _ M' ≫ ihomFamily.π q _ := by
    rw [lift_ι_assoc, ihomFamily.lift_π]
  have hl'v : (A ⊗ K) ◁ (l' ≫ ι q f M) ≫ ev q f = L := by
    rw [lift_ι, ihomFamily.whiskerLeft_lift_ev]
  refine ⟨⟨⟨l', hom_ext' ?_ ?_, hom_ext' ?_ ?_⟩⟩⟩
  · rw [Category.assoc, hl'π, hbπ]
  · rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc, hl'v,
      reassoc_of% whiskerLeft_swapInv, ← MonoidalCategory.whiskerLeft_comp_assoc,
      reassoc_of% hls, hsv, reassoc_of% swapInv_swap]
  · rw [Category.assoc, restr_ι_assoc, ihomFamily.restr_π, hl'π]
  · rw [Category.assoc, whiskerLeft_comp_restr_ev, hl'v, hL]

end markedFamily

end SSet
