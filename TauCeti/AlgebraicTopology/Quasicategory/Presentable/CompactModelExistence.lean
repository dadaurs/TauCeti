/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactModel
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SliceFactorization
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ArrowFactorization
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategoryPointwise
import TauCeti.AlgebraicTopology.Quasicategory.Slice.ToEdge
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalPresentable

/-!
# Compact models exist

Let `p : X ⟶ S` be a coCartesian fibration with `κ`-accessible fibers and enough compact colimits,
where `S` is a strict Segal quasicategory with fewer than `κ` nondegenerate simplices, let
`g : X ⟶ E` be a strict compact embedding, and let `A` be a section of `p` which sends the edges
of a set `M` to coCartesian edges. We show that every map from a compact object `N₀` of `Fun(S, E)`
to `A ≫ g` factors through a map `U : N ⟶ A ≫ g` with `N` compact such that the restriction of `U`
to every edge in `M` is modelled by a coCartesian edge of `X` with compact source. This is the
input for lifting `N` to a functor to `X`.

The proof applies the simultaneous factorization theorem for the restriction functors
`Fun(S, E) ⟶ Fun(Δ[1], E)`, one for each edge in `M`.

## Main result

* `SSet.IsStrictCompactEmbedding.exists_compactModel`
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  Simplicial

namespace SSet

open HomotopyCategory coCartesianArrows

variable {κ : Cardinal.{w}}

section

variable {X S E : SSet.{u}} {p : X ⟶ S} {g : X ⟶ E}

/-- A functor `Δ[1] ⟶ X` sends all edges to coCartesian edges if it does so for the
nondegenerate one. -/
private lemma isCoCartesian_map_of_edge [InnerFibration p] [S.Quasicategory] {f : Δ[1] ⟶ X}
    (hf : (Edge.mk' (yonedaEquiv f)).IsCoCartesian p) {x y : Δ[1] _⦋0⦌} (a : Edge x y) :
    (a.map f).IsCoCartesian p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have h (i : Fin 2) (h₀ : a.edge 0 = i) (h₁ : a.edge 1 = i) : (a.map f).IsCoCartesian p := by
    have h : a.edge = (Edge.id (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)).edge := by
      refine stdSimplex.ext _ _ fun j ↦ ?_
      fin_cases j
      · exact h₀
      · exact h₁
    refine Edge.IsCoCartesian.of_edge_eq
      (f := (Edge.id (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)).map f)
      (((Edge.isEquivalence_id _).map f).isCoCartesian p) ?_
    rw [Edge.map_edge, Edge.map_edge, h]
  have hle : a.edge 0 ≤ a.edge 1 := stdSimplex.monotone_apply _ (Fin.zero_le 1)
  obtain ⟨i, hi⟩ : ∃ i, a.edge 0 = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, a.edge 1 = j := ⟨_, rfl⟩
  rw [hi, hj] at hle
  by_cases hij : i = j
  · exact h i hi (hj.trans hij.symm)
  · refine hf.of_edge_eq ?_
    rw [Edge.map_edge, Edge.mk'_edge, ← Category.id_comp f, yonedaEquiv_comp, Category.id_comp]
    congr 1
    refine stdSimplex.ext _ _ fun k ↦ ?_
    fin_cases k
    · refine Eq.trans ?_ hi.symm
      change (0 : Fin 2) = i
      lia
    · refine Eq.trans ?_ hj.symm
      change (1 : Fin 2) = j
      lia

/-- A coCartesian edge of a section is a vertex of the coCartesian arrows. -/
private lemma exists_vertex [InnerFibration p] [S.Quasicategory] {A : S ⟶ X} (hA : A ≫ p = 𝟙 S)
    {s t : S _⦋0⦌} (e : Edge s t) (he : (e.map A).IsCoCartesian p) :
    ∃ a : (coCartesianArrows p e : SSet) _⦋0⦌, lift (𝟙 _) (const a) ≫
      coCartesianLifts.universal p (yonedaEquiv.symm e.edge) = yonedaEquiv.symm e.edge ≫ A := by
  let φ : Δ[0] ⟶ (coCartesianArrows p e : SSet) := coCartesianLifts.homEquiv.symm
    ⟨fst _ _ ≫ yonedaEquiv.symm e.edge ≫ A, by rw [Category.assoc, Category.assoc, hA,
      Category.comp_id], fun z x y a ↦ by
        have h : lift (𝟙 _) (const z) ≫ fst (Δ[1] : SSet.{u}) Δ[0] ≫ yonedaEquiv.symm e.edge ≫ A =
          yonedaEquiv.symm e.edge ≫ A := by rw [lift_fst_assoc, Category.id_comp]
        rw [h]
        refine isCoCartesian_map_of_edge (he.of_edge_eq ?_) a
        rw [Edge.map_edge, Edge.mk'_edge, yonedaEquiv_comp, Equiv.apply_symm_apply]⟩
  refine ⟨yonedaEquiv φ, ?_⟩
  have h : (coCartesianLifts.homEquiv φ).val = fst _ _ ≫ yonedaEquiv.symm e.edge ≫ A :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [coCartesianLifts.homEquiv_coe] at h
  have h' : lift (𝟙 _) (const (yonedaEquiv φ)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (const (yonedaEquiv (𝟙 Δ[0]))) ≫ Δ[1] ◁ φ := by
    rw [lift_whiskerLeft, const_comp, ← yonedaEquiv_comp, Category.id_comp]
  rw [h', Category.assoc, h, lift_fst_assoc, Category.id_comp]

/-- The objects over `x'` which are equivalent to coCartesian arrows with compact source, where `x'`
is only propositionally equal to the arrow underlying `a`. -/
private def IsCompactOver' (κ : Cardinal.{w}) (p : X ⟶ S) (g : X ⟶ E)
    {s t : S _⦋0⦌} {e : Edge s t} (a : (coCartesianArrows p e : SSet) _⦋0⦌)
    (x' : ((ihom Δ[1]).obj E) _⦋0⦌)
    (v : (slice (const x' : Δ[0] ⟶ (ihom Δ[1]).obj E)) _⦋0⦌) : Prop :=
  ∀ v', v ≍ v' → IsCompactOver κ p e g a v'

private lemma isCompactOver'_iff {s t : S _⦋0⦌} {e : Edge s t}
    (a : (coCartesianArrows p e : SSet) _⦋0⦌)
    (v : (slice (const ((toArrow p e g).app _ a) : Δ[0] ⟶ (ihom Δ[1]).obj E)) _⦋0⦌) :
    IsCompactOver' κ p g a _ v ↔ IsCompactOver κ p e g a v :=
  ⟨fun h ↦ h v .rfl, fun h _ h' ↦ (eq_of_heq h') ▸ h⟩

variable [CoCartesianFibration p]

/-- An object of `Fun(Δ[1], E)` which is equivalent to a coCartesian arrow with compact source
gives a compact model. -/
private lemma exists_compactModel {N : S ⟶ E} {A : S ⟶ X} (U : Homotopy N (A ≫ g))
    {s t : S _⦋0⦌} (e : Edge s t) {a : (coCartesianArrows p e : SSet) _⦋0⦌}
    (ha : lift (𝟙 _) (const a) ≫ coCartesianLifts.universal p (yonedaEquiv.symm e.edge) =
      yonedaEquiv.symm e.edge ≫ A)
    (v : (slice (const ((toArrow p e g).app _ a) : Δ[0] ⟶ (ihom Δ[1]).obj E)) _⦋0⦌)
    (hπ : (slice.π _).app _ v = (ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e.edge ≫ N))
    (hU : (evalAt (stdSimplex.obj₀Equiv.symm 0) E).app _ (slice.toEdge v).edge =
      (U.component s).edge)
    (hv : IsCompactOver κ p e g a v) : Nonempty (CompactModel κ p U e) := by
  obtain ⟨w, hw, α, hα⟩ := hv
  let B := (slice.π _).app _ w
  let b := slice.toEdge w
  let P : Δ[1] ⟶ X :=
    lift (𝟙 _) (const B) ≫ coCartesianLifts.universal p (yonedaEquiv.symm e.edge)
  have hP : (slice.π _).app _ ((toArrowOver p e g a).app _ w) =
      (ihomObj₀Equiv _ _).symm (P ≫ g) := by
    rw [← NatTrans.comp_app_apply, toArrowOver_π, NatTrans.comp_app_apply, toArrow_app]
  let H := ihomEdgeEquiv _ _ ((α.map (slice.π _)).ofEq hP hπ)
  have hH (i) : (H.component i).IsEquivalence := by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff, Equiv.symm_apply_apply]
    exact ((Edge.isEquivalence_ofEq_iff _ _).2 (hα.map _)).map _
  let i₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let i₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let e₀₁ : Edge i₀ i₁ :=
    Edge.mk (yonedaEquiv (𝟙 Δ[1])) (by ext a; fin_cases a; rfl) (by ext a; fin_cases a; rfl)
  have he₀₁ : (yonedaEquiv.symm e.edge).app _ e₀₁.edge = e.edge := by
    change (yonedaEquiv.symm e.edge).app _ (yonedaEquiv (𝟙 Δ[1])) = _
    rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hsrc : ((source p e).app _ B).val = P.app _ i₀ := source_app_coe p e B
  have htgt : ((source p e).app _ a).val = A.app _ s := by
    have h := source_app_coe p e a
    rw [ha, NatTrans.comp_app_apply, e.yonedaEquiv_symm_edge_app_zero] at h
    exact h
  let c : Edge (P.app _ i₀) (A.app _ s) := (b.map (source p e ≫ (fiber p s).ι)).ofEq hsrc htgt
  exact ⟨{
    src := P.app _ i₀
    tgt := P.app _ i₁
    edge := e₀₁.map P
    isCoCartesian := coCartesianLifts.isCoCartesian_universal B e₀₁
    isFiberwiseCompact := ⟨s, _, hsrc, hw⟩
    srcEdge := (H.component i₀).ofEq rfl (by
      rw [NatTrans.comp_app_apply, e.yonedaEquiv_symm_edge_app_zero])
    isEquivalence_srcEdge := (Edge.isEquivalence_ofEq_iff _ _).2 (hH i₀)
    tgtEdge := (H.component i₁).ofEq rfl (by
      rw [NatTrans.comp_app_apply, e.yonedaEquiv_symm_edge_app_one])
    isEquivalence_tgtEdge := (Edge.isEquivalence_ofEq_iff _ _).2 (hH i₁)
    comm := by
      refine homMk_square_of_edge_eq (H.homMk_component_naturality e₀₁) rfl
        (Edge.ofEq_edge _ _ _).symm (Edge.ofEq_edge _ _ _).symm ?_
      rw [Edge.map_edge, Edge.map_edge, NatTrans.comp_app_apply, he₀₁]
    toSection := c
    map_toSection := by
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (Edge.isEquivalence_id s)
      refine (congrArg (fun f ↦ f.app (op ⦋1⦌) ((source p e).app _ b.edge))
        (fiber.ι_comp p s)).trans ?_
      exact const_app_one s _
    comm' := by
      have h := homMk_comp_homMk
        ((slice.toEdgeCompStruct α).map (evalAt (stdSimplex.obj₀Equiv.symm 0) E))
      refine homMk_comp_homMk_eq_of_edge_eq ?_ (Edge.map_edge _ _ |>.trans hU) ?_ h
      · refine Eq.trans ?_ (Edge.ofEq_edge _ _ _).symm
        rw [Homotopy.component_eq_ofEq_map_evalAt]
        refine Eq.trans ?_ (Edge.ofEq_edge _ _ _).symm
        rw [Equiv.symm_apply_apply, Edge.map_edge, Edge.map_edge]
        exact congrArg (fun x ↦ (evalAt i₀ E).app _ x)
          (Edge.ofEq_edge (α.map (slice.π _)) hP hπ).symm
      · refine Eq.trans ?_ (congrArg (fun x ↦ g.app _ x) (Edge.ofEq_edge _ hsrc htgt).symm)
        rw [Edge.map_edge, toArrowOver_toEdge, ← NatTrans.comp_app_apply, toArrow_evalAt_zero]
        rfl }⟩

private lemma exists_compactModel' {N : S ⟶ E} {A : S ⟶ X} (U : Homotopy N (A ≫ g))
    {s t : S _⦋0⦌} (e : Edge s t) {a : (coCartesianArrows p e : SSet) _⦋0⦌}
    (ha : lift (𝟙 _) (const a) ≫ coCartesianLifts.universal p (yonedaEquiv.symm e.edge) =
      yonedaEquiv.symm e.edge ≫ A)
    {x' : ((ihom Δ[1]).obj E) _⦋0⦌} (hx' : x' = (toArrow p e g).app _ a)
    (v : (slice (const x' : Δ[0] ⟶ (ihom Δ[1]).obj E)) _⦋0⦌)
    (hπ : (slice.π _).app _ v = (ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e.edge ≫ N))
    (hU : (evalAt (stdSimplex.obj₀Equiv.symm 0) E).app _ (slice.toEdge v).edge =
      (U.component s).edge)
    (hv : IsCompactOver' κ p g a x' v) : Nonempty (CompactModel κ p U e) := by
  subst hx'
  exact exists_compactModel U e ha v hπ hU ((isCompactOver'_iff a v).1 hv)

end

section

variable {X S E : SSet.{w + 1}} {p : X ⟶ S} {g : X ⟶ E} [CoCartesianFibration p]
  [S.IsStrictSegal] [S.Quasicategory] [E.Quasicategory]

private lemma IsStrictCompactEmbedding.exists_isCompactOver' (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    [HasColimitsOfSize.{w, w + 1} E] [IsCardinalAccessible E κ] {s t : S _⦋0⦌} {e : Edge s t}
    (a : (coCartesianArrows p e : SSet) _⦋0⦌)
    {x' : ((ihom Δ[1]).obj E) _⦋0⦌} (hx' : x' = (toArrow p e g).app _ a) :
    (∀ v : (slice (const x' : Δ[0] ⟶ (ihom Δ[1]).obj E)) _⦋0⦌,
      IsCardinalCompact ((slice.π _).app _ v) κ → ∃ q, Nonempty (Edge v q) ∧
        IsCompactOver' κ p g a x' q ∧ IsCardinalCompact ((slice.π _).app _ q) κ) ∧
    ∀ (q : infiniteSpine ⟶ slice (const x' : Δ[0] ⟶ (ihom Δ[1]).obj E)),
      (∀ k, IsCompactOver' κ p g a x' (q.app _ k)) → ∀ b, coslice.IsColimit q b →
        IsCompactOver' κ p g a x' ((coslice.π q).app _ b) := by
  subst hx'
  simp only [isCompactOver'_iff]
  exact ⟨hg.exists_isCompactOver hp hκ hκ' a, hg.isCompactOver_of_isColimit hp hκ hκ' a⟩

/-- **Compact models exist.** Let `A` be a section of `p` which sends the edges of `M` to
coCartesian edges. Every map from a compact object `N₀` of `Fun(S, E)` to `A ≫ g` factors through
a map `U : N ⟶ A ≫ g` from a compact object such that the restriction of `U` to every edge in `M`
is modelled by a coCartesian edge of `X` with compact source. -/
theorem IsStrictCompactEmbedding.exists_compactModel (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    [HasColimitsOfSize.{w, w + 1} E] [IsCardinalAccessible E κ] (hS : HasCardinalLT S.N κ)
    {A : S ⟶ X} (hA : A ≫ p = 𝟙 S) {M : Set (S _⦋1⦌)}
    (hM : ∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t), e.edge ∈ M → (e.map A).IsCoCartesian p)
    {N₀ : S ⟶ E} (U₀ : Homotopy N₀ (A ≫ g)) (hN₀ : ∀ s, IsCardinalCompact (N₀.app _ s) κ) :
    ∃ (N : S ⟶ E) (γ : Homotopy N₀ N) (U : Homotopy N (A ≫ g)),
      (∀ s, IsCardinalCompact (N.app _ s) κ) ∧
      homMk ((ihomEdgeEquiv _ _).symm γ) ≫ homMk ((ihomEdgeEquiv _ _).symm U) =
        homMk ((ihomEdgeEquiv _ _).symm U₀) ∧
      ∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t), e.edge ∈ M → Nonempty (CompactModel κ p U e) := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} E κ
  have := isCardinalAccessible_ihom (D := E) hκ hκ' hS
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} ((ihom S).obj E) κ
  have hcompact (F : S ⟶ E) : IsCardinalCompact ((ihomObj₀Equiv S E).symm F) κ ↔
      ∀ s, IsCardinalCompact (F.app _ s) κ := by
    rw [isCardinalCompact_ihom_iff hκ hκ' hS]
    simp only [evalAt_app_ihomObj₀Equiv_symm]
  let ε (r : M) : Edge (S.δ 1 r.val) (S.δ 0 r.val) := Edge.mk' r.val
  have hε (r : M) : (ε r).edge = r.val := Edge.mk'_edge _
  let φ (r : M) : Δ[1] ⟶ S := yonedaEquiv.symm r.val
  have hι : HasCardinalLT M κ := ((hasCardinalLT_N_iff hκ' S).1 hS).of_injective
    (fun r ↦ (⟨1, r.val⟩ : Σ n : ℕ, S _⦋n⦌)) fun r r' h ↦ Subtype.ext (by simpa using h)
  choose a ha using fun r : M ↦ exists_vertex hA (ε r) (hM (ε r) (by rw [hε]; exact r.property))
  let x : ((ihom S).obj E) _⦋0⦌ := (ihomObj₀Equiv S E).symm (A ≫ g)
  let Θ (r : M) : (ihom S).obj E ⟶ (ihom Δ[1]).obj E := (pre (φ r)).app E
  have hΘ (r : M) (F : S ⟶ E) :
      (Θ r).app _ ((ihomObj₀Equiv S E).symm F) = (ihomObj₀Equiv _ E).symm (φ r ≫ F) :=
    pre_app_app_ihomObj₀Equiv_symm _ _
  have hx (r : M) : (Θ r).app _ x = (toArrow p (ε r) g).app _ (a r) := by
    rw [hΘ, toArrow_app, ha, hε, Category.assoc]
  have (r : M) : PreservesCardinalSmallColimits (Θ r) κ :=
    PreservesCardinalSmallColimits.of_preservesColimitsOfSize.{w, w + 1} (Θ r) κ
  have hΘc (r : M) (F : ((ihom S).obj E) _⦋0⦌) (hF : IsCardinalCompact F κ) :
      IsCardinalCompact ((Θ r).app _ F) κ := by
    obtain ⟨F, rfl⟩ := (ihomObj₀Equiv S E).symm.surjective F
    rw [hΘ, isCardinalCompact_ihom_iff hκ hκ' (hasCardinalLT_of_finite _ κ hκ.aleph0_le)]
    intro i
    rw [evalAt_app_ihomObj₀Equiv_symm, NatTrans.comp_app_apply]
    exact (hcompact F).1 hF _
  obtain ⟨u, hu, hu'⟩ := slice.exists_toEdge_edge_eq ((ihomEdgeEquiv _ _).symm U₀)
  obtain ⟨u', hc, ⟨α⟩, hQ⟩ := slice.exists_isCardinalCompact_forall hκ hκ' hι Θ hΘc x _
    (fun r ↦ rfl) (fun r ↦ IsCompactOver' κ p g (a r) _)
    (fun r v hv ↦ (hg.exists_isCompactOver' hp hκ hκ' (a r) (hx r)).1 _ (by
      rw [← NatTrans.comp_app_apply, slice.map_π, NatTrans.comp_app_apply]
      exact hΘc r _ hv))
    (fun r ↦ (hg.exists_isCompactOver' hp hκ hκ' (a r) (hx r)).2) u
    (by rw [hu, hcompact]; exact hN₀)
  let N := ihomObj₀Equiv S E ((slice.π _).app _ u')
  have hN : (slice.π _).app _ u' = (ihomObj₀Equiv S E).symm N := (Equiv.symm_apply_apply _ _).symm
  let U := ihomEdgeEquiv _ _ ((slice.toEdge u').ofEq hN rfl)
  have hU : ((ihomEdgeEquiv _ _).symm U).edge = (slice.toEdge u').edge :=
    (congrArg (fun k : Edge _ _ ↦ k.edge) (Equiv.symm_apply_apply _ _)).trans
      (Edge.ofEq_edge (slice.toEdge u') hN rfl)
  refine ⟨N, ihomEdgeEquiv _ _ ((α.map (slice.π _)).ofEq hu hN), U, ?_, ?_, fun s t e he ↦ ?_⟩
  · rw [← hcompact, ← hN]
    exact hc
  · refine homMk_comp_homMk_eq_of_edge_eq ?_ ?_ ?_ (homMk_comp_homMk (slice.toEdgeCompStruct α))
    · refine Eq.trans ?_ (congrArg (fun k : Edge _ _ ↦ k.edge) (Equiv.symm_apply_apply _ _).symm)
      exact (Edge.ofEq_edge (α.map (slice.π _)) hu hN).symm
    · exact hU.symm
    · exact hu'
  · suffices h : ∀ r : M, Nonempty (CompactModel κ p U (ε r)) by
      rcases e with ⟨y, rfl, rfl⟩
      exact h ⟨y, he⟩
    intro r
    refine exists_compactModel' U (ε r) (ha r) (hx r) _ ?_ ?_ (hQ r)
    · rw [← NatTrans.comp_app_apply, slice.map_π, NatTrans.comp_app_apply, hN, hΘ, hε]
    · rw [slice.toEdge_map_app_edge, ← NatTrans.comp_app_apply, pre_app_comp_evalAt,
        Homotopy.component_eq_ofEq_map_evalAt]
      refine Eq.trans ?_ (Edge.ofEq_edge _ _ _).symm
      rw [Edge.map_edge, hU]
      have h := (ε r).yonedaEquiv_symm_edge_app_zero
      rw [hε] at h
      exact congrArg (fun k ↦ (evalAt k E).app _ (slice.toEdge u').edge) h

end

end SSet
