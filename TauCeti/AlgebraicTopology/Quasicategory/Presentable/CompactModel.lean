/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.StrictEmbedding
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.EquivalentEdges
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.VertexReplacement

/-!
# Lifting functors with compact values
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}} {X S E : SSet.{u}} {p : X ⟶ S} {g : X ⟶ E}

/-- A `κ`-compact model of the edge `e` of a functor `N : S ⟶ E` over a functor `A : S ⟶ X`: a
coCartesian edge `f` of `X` with fibrewise `κ`-compact source, with an equivalence from its image in
`E` to `N e`, such that the composite of its source with `N ⟶ A ≫ g` comes from an edge of the
fibre. -/
structure CompactModel (κ : Cardinal.{w}) (p : X ⟶ S) [CoCartesianFibration p] {N : S ⟶ E}
    {A : S ⟶ X} (U : Homotopy N (A ≫ g)) {s t : S _⦋0⦌} (e : Edge s t) where
  /-- The source. -/
  src : X _⦋0⦌
  /-- The target. -/
  tgt : X _⦋0⦌
  /-- The coCartesian edge. -/
  edge : Edge src tgt
  isCoCartesian : edge.IsCoCartesian p
  isFiberwiseCompact : IsFiberwiseCompact κ p src
  /-- The equivalence of the sources. -/
  srcEdge : Edge (g.app _ src) (N.app _ s)
  isEquivalence_srcEdge : srcEdge.IsEquivalence
  /-- The equivalence of the targets. -/
  tgtEdge : Edge (g.app _ tgt) (N.app _ t)
  isEquivalence_tgtEdge : tgtEdge.IsEquivalence
  /-- The equivalences are compatible with the edge. -/
  comm : homMk (edge.map g) ≫ homMk tgtEdge = homMk srcEdge ≫ homMk (e.map N)
  /-- The map from the source to `A`. -/
  toSection : Edge src (A.app _ s)
  map_toSection : (toSection.map p).IsEquivalence
  comm' : homMk srcEdge ≫ homMk (U.component s) = homMk (toSection.map g)

variable [CoCartesianFibration p] [X.Quasicategory] [E.Quasicategory] [S.Quasicategory]

omit [CoCartesianFibration p] [S.Quasicategory] in
/-- An equivalence between two images of a fully faithful functor, given as a pair of equivalences
to a common object, comes from an equivalence. -/
private lemma exists_isEquivalence_lift [IsFullyFaithful g] {x x' : X _⦋0⦌} {y : E _⦋0⦌}
    {a : Edge (g.app _ x) y} (ha : a.IsEquivalence) {c : Edge (g.app _ x') y}
    (hc : c.IsEquivalence) :
    ∃ b : Edge x x', b.IsEquivalence ∧ homMk (b.map g) ≫ homMk c = homMk a := by
  have : IsIso (homMk a) := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ha
  have : IsIso (homMk c) := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hc
  let ψ : mk (g.app _ x) ⟶ mk (g.app _ x') := homMk a ≫ inv (homMk c)
  obtain ⟨φ, hφ⟩ := (mapHomotopyCategory g).map_surjective (X := mk x) (Y := mk x') ψ
  obtain ⟨b, rfl⟩ := homMk_surjective φ
  replace hφ : homMk (b.map g) = homMk a ≫ inv (homMk c) :=
    (mapHomotopyCategory_map_homMk g b).symm.trans hφ
  refine ⟨b, ?_, by rw [hφ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  rw [← Edge.isEquivalence_map_iff_of_isFullyFaithful g,
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, hφ]
  infer_instance

omit [CoCartesianFibration p] [S.Quasicategory] in
/-- Fully faithful functors reflect relations between composites. -/
private lemma homMk_comp_eq_of_map [IsFullyFaithful g] {x y y' z : X _⦋0⦌} {a : Edge x y}
    {b : Edge y z} {a' : Edge x y'} {b' : Edge y' z}
    (h : homMk (a.map g) ≫ homMk (b.map g) = homMk (a'.map g) ≫ homMk (b'.map g)) :
    homMk a ≫ homMk b = homMk a' ≫ homMk b' := by
  apply (mapHomotopyCategory g).map_injective
  rw [Functor.map_comp, Functor.map_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
  exact h

omit [CoCartesianFibration p] [X.Quasicategory] [E.Quasicategory] [S.Quasicategory] in
/-- Commutative squares in the homotopy category only depend on the underlying edges. -/
lemma HomotopyCategory.homMk_square_of_edge_eq {x y₁ y₂ z x' y₁' y₂' z' : E _⦋0⦌} {e₁ : Edge x y₁}
    {f₁ : Edge y₁ z} {e₂ : Edge x y₂} {f₂ : Edge y₂ z} {e₁' : Edge x' y₁'} {f₁' : Edge y₁' z'}
    {e₂' : Edge x' y₂'} {f₂' : Edge y₂' z'} (he₁ : e₁.edge = e₁'.edge) (hf₁ : f₁.edge = f₁'.edge)
    (he₂ : e₂.edge = e₂'.edge) (hf₂ : f₂.edge = f₂'.edge)
    (h : homMk e₁ ≫ homMk f₁ = homMk e₂ ≫ homMk f₂) :
    homMk e₁' ≫ homMk f₁' = homMk e₂' ≫ homMk f₂' := by
  obtain rfl : x = x' := by rw [← e₁.src_eq, ← e₁'.src_eq, he₁]
  obtain rfl : z = z' := by rw [← f₁.tgt_eq, ← f₁'.tgt_eq, hf₁]
  exact homMk_comp_homMk_eq_comp_of_edge_eq he₁ hf₁ he₂ hf₂ h

/-- The lift of a functor with compact models is given by compact models. -/
private lemma isCoCartesian_of_compactModel (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) {N : S ⟶ E} {A N' : S ⟶ X} {U : Homotopy N (A ≫ g)}
    (χ : ∀ s, Edge (g.app _ (N'.app _ s)) (N.app _ s)) (hχ : ∀ s, (χ s).IsEquivalence)
    (hχ' : ∀ {s t : S _⦋0⦌} (e : Edge s t), homMk ((e.map N').map g) ≫ homMk (χ t) =
      homMk (χ s) ≫ homMk (e.map N)) (l : ∀ s, Edge (N'.app _ s) (A.app _ s))
    (hl : ∀ s, homMk (χ s) ≫ homMk (U.component s) = homMk ((l s).map g))
    {s t : S _⦋0⦌} (e : Edge s t) (m : CompactModel κ p U e) :
    IsFiberwiseCompact κ p (N'.app _ s) ∧ ((l s).map p).IsEquivalence ∧
      (e.map N').IsCoCartesian p := by
  have := hg.isFullyFaithful
  obtain ⟨b₀, hb₀, h₀⟩ := exists_isEquivalence_lift m.isEquivalence_srcEdge (hχ s)
  obtain ⟨b₁, hb₁, h₁⟩ := exists_isEquivalence_lift m.isEquivalence_tgtEdge (hχ t)
  let z : (fiber p (p.app _ (N'.app _ s)) : SSet) _⦋0⦌ :=
    ⟨N'.app _ s, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simp)⟩
  refine ⟨⟨_, z, rfl, hp.isCardinalCompact_of_isCoCartesian m.isFiberwiseCompact (f := b₀)
    (hb₀.isCoCartesian p)⟩,
    ?_, m.isCoCartesian.of_comp_eq_comp hb₀ hb₁ (homMk_comp_eq_of_map (g := g) ?_)⟩
  · have h : homMk b₀ ≫ homMk (l s) = homMk m.toSection := by
      rw [← Category.comp_id (homMk m.toSection), ← homMk_id]
      refine homMk_comp_eq_of_map (g := g) ?_
      rw [← hl, ← Category.assoc, h₀, m.comm', Edge.map_id, homMk_id, Category.comp_id]
    have h' := congrArg (mapHomotopyCategory p).map h
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at h'
    have : IsIso (homMk (b₀.map p)) :=
      (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hb₀.map p)
    have : IsIso (homMk (m.toSection.map p)) :=
      (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 m.map_toSection
    replace h' : homMk (b₀.map p) ≫ homMk ((l s).map p) = homMk (m.toSection.map p) := h'
    rw [← IsIso.eq_inv_comp] at h'
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, h']
    infer_instance
  · have : IsIso (homMk (χ t)) := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hχ t)
    rw [← cancel_mono (homMk (χ t)), Category.assoc, Category.assoc, h₁, m.comm, hχ',
      ← Category.assoc, h₀]

/-- **Lifting functors with compact models.** -/
theorem IsStrictCompactEmbedding.exists_lift_of_compactModel (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) {N : S ⟶ E} {A : S ⟶ X} (U : Homotopy N (A ≫ g))
    {M : Set (S _⦋1⦌)} (hM : ∀ s, S.σ 0 s ∈ M)
    (hU : ∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t), e.edge ∈ M → Nonempty (CompactModel κ p U e)) :
    ∃ (N' : S ⟶ X) (l : Homotopy N' A) (χ : ∀ s, Edge (g.app _ (N'.app _ s)) (N.app _ s)),
      (∀ s, (χ s).IsEquivalence ∧ homMk (χ s) ≫ homMk (U.component s) =
        homMk ((l.component s).map g)) ∧
      (∀ s, IsFiberwiseCompact κ p (N'.app _ s)) ∧ (∀ s, ((l.component s).map p).IsEquivalence) ∧
      ∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t), e.edge ∈ M → (e.map N').IsCoCartesian p := by
  let m (s : S _⦋0⦌) : CompactModel κ p U (Edge.id s) := (hU (Edge.id s) (hM s)).some
  obtain ⟨N₁, hN₁, hN₁'⟩ := exists_equivalentFunctors_of_vertices N _ _
    fun s ↦ (m s).isEquivalence_srcEdge
  obtain ⟨c, hc⟩ := EquivalentFunctors.iff_exists_edge.1 hN₁'
  let C := ihomEdgeEquiv _ _ c
  have hC (s) : (C.component s).IsEquivalence := by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff, Equiv.symm_apply_apply]
    exact hc.map _
  obtain ⟨v, hv⟩ := homMk_surjective (homMk c ≫ homMk ((ihomEdgeEquiv _ _).symm U))
  let V := ihomEdgeEquiv _ _ v
  have hV (s) : homMk (C.component s) ≫ homMk (U.component s) = homMk (V.component s) :=
    Homotopy.homMk_component_comp_homMk_component_eq C U V (by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hv]) s
  have : Mono (ι₁ : S ⟶ S ⊗ Δ[1]) := mono_of_mono_fac (h := 𝟙 S) (ι₁_fst S)
  obtain ⟨l, hl, hl'⟩ := hg.exists_lift ι₁ (a := A) (b := V.h) V.h₁.symm (by
    rintro ⟨s, i⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · refine ⟨(m s).src, (hN₁ s).symm.trans ?_⟩
      exact congrArg (fun f ↦ f.app (op ⦋0⦌) s) V.h₀.symm
    · refine ⟨A.app _ s, ?_⟩
      exact congrArg (fun f ↦ f.app (op ⦋0⦌) s) V.h₁.symm)
  have hN : (ι₀ ≫ l) ≫ g = N₁ := by rw [Category.assoc, hl', V.h₀]
  let L : Homotopy (ι₀ ≫ l) A := Homotopy.mk' l rfl hl
  let χ (s : S _⦋0⦌) : Edge (g.app _ ((ι₀ ≫ l).app _ s)) (N.app _ s) :=
    (C.component s).ofEq (by rw [← hN, NatTrans.comp_app_apply]) rfl
  have hχC (s) : (C.component s).edge = (χ s).edge :=
    (Edge.ofEq_edge _ (by rw [← hN, NatTrans.comp_app_apply]) rfl).symm
  have hχ (s) : (χ s).IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 (hC s)
  have hL (s) : homMk (χ s) ≫ homMk (U.component s) = homMk ((L.component s).map g) := by
    refine homMk_comp_homMk_eq_of_edge_eq (hχC _) rfl ?_ (hV s)
    rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
      Category.assoc, ← hl']
    rfl
  have key {s t : S _⦋0⦌} (e : Edge s t) (he : e.edge ∈ M) :=
    isCoCartesian_of_compactModel hg hp χ hχ (fun {s t} e ↦ by
      refine homMk_square_of_edge_eq ?_ (hχC _) (hχC _) rfl (C.homMk_component_naturality e)
      rw [← hN, Edge.map_edge, Edge.map_edge, Edge.map_edge, NatTrans.comp_app_apply])
        L.component hL e (hU e he).some
  exact ⟨ι₀ ≫ l, L, χ, fun s ↦ ⟨hχ s, hL s⟩, fun s ↦ (key (Edge.id s) (hM s)).1,
    fun s ↦ (key (Edge.id s) (hM s)).2.1, fun s t e he ↦ (key e he).2.2⟩

end SSet
