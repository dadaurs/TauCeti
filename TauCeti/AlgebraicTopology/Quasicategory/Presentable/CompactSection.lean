/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseCompact
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.EquivalentEdges
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalProduct
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Straightening
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactFunctorExtension
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactModelExistence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseTrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.StrictEmbedding

/-!
# Sections with compact values

Let `p : X ⟶ S` be a coCartesian fibration with `κ`-accessible fibers and enough compact colimits,
where `S` is a strict Segal quasicategory with fewer than `κ` nondegenerate simplices, and let `A`
be a section of `p` which sends the edges of a set `M` to coCartesian edges. We show that every map
`c ⟶ A s` from a compact object of the fiber over `s` factors through `A' s` for a map `A' ⟶ A` of
sections, where `A'` has compact values and also sends the edges of `M` to coCartesian edges.

For the symmetric monoidal structure `C^⊗ ⟶ Fin_*` of a `κ`-presentably symmetric monoidal
category, and `M` the set of inert edges, this says that every map from a compact object to the
underlying object of a commutative algebra `A` factors through the underlying object of an algebra
over `A` whose underlying object is compact.

## Main result

* `SSet.HasAccessibleFibers.exists_compact_section`
-/

public section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}} {X S E : SSet.{w + 1}} {p : X ⟶ S} [CoCartesianFibration p]
  [S.IsStrictSegal] [S.Quasicategory]

/-- The factorization theorem in the presence of a strict compact embedding. -/
private lemma IsStrictCompactEmbedding.exists_compact_section [E.Quasicategory] {g : X ⟶ E}
    (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    [HasColimitsOfSize.{w, w + 1} E] [IsCardinalAccessible E κ] (hS : HasCardinalLT S.N κ)
    {A : S ⟶ X} (hA : A ≫ p = 𝟙 S) {M : Set (S _⦋1⦌)} (hM₀ : ∀ s, S.σ 0 s ∈ M)
    (hM : ∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t), e.edge ∈ M → (e.map A).IsCoCartesian p)
    (s : S _⦋0⦌) {c : X _⦋0⦌} (hc : IsFiberwiseCompact κ p c) (f : Edge c (A.app _ s)) :
    ∃ (A' : S ⟶ X) (k : Homotopy A' A) (q : Edge c (A'.app _ s)), A' ≫ p = 𝟙 S ∧
      k.h ≫ p = fst _ _ ∧ (∀ t, IsFiberwiseCompact κ p (A'.app _ t)) ∧
      (∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t), e.edge ∈ M → (e.map A').IsCoCartesian p) ∧
      homMk q ≫ homMk (k.component s) = homMk f := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have := hg.isFullyFaithful
  -- Factor the image of `f` in `E` through a functor with compact values.
  obtain ⟨N₀, U₀, η, hN₀, hη⟩ := exists_compact_extension hκ hκ' hS (A ≫ g) s
    (hg.isCardinalCompact_app c hc) (f.map g)
  obtain ⟨N, γ, U, -, hγ, hU⟩ := hg.exists_compactModel hp hκ hκ' hS hA hM U₀ hN₀
  obtain ⟨N', l, χ, hχ, hN', hl, hN''⟩ := hg.exists_lift_of_compactModel hp U hM₀ hU
  -- Lift the map from `c`.
  have : IsIso (homMk (χ s)) := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hχ s).1
  let ψ : HomotopyCategory.mk (g.app _ c) ⟶ HomotopyCategory.mk (g.app _ (N'.app _ s)) :=
    homMk η ≫ homMk (γ.component s) ≫ inv (homMk (χ s))
  obtain ⟨φ, hφ⟩ := (mapHomotopyCategory g).map_surjective (X := HomotopyCategory.mk c)
    (Y := HomotopyCategory.mk (N'.app _ s)) ψ
  obtain ⟨q₀, rfl⟩ := homMk_surjective φ
  replace hφ : homMk (q₀.map g) = homMk η ≫ homMk (γ.component s) ≫ inv (homMk (χ s)) :=
    (mapHomotopyCategory_map_homMk g q₀).symm.trans hφ
  have hq₀ : homMk q₀ ≫ homMk (l.component s) = homMk f := by
    apply (mapHomotopyCategory g).map_injective
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk]
    refine Eq.trans ?_ hη
    have h : homMk (γ.component s) ≫ homMk (U.component s) = homMk (U₀.component s) :=
      Homotopy.homMk_component_comp_homMk_component_eq _ _ _ hγ s
    refine (congrArg₂ (· ≫ ·) hφ (hχ s).2.symm).trans ?_
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc]
    exact congrArg _ h
  -- Straighten the lift over `S`.
  obtain ⟨A', h, k, hA', hk, hh, hhk⟩ := exists_strict_of_isEquivalence_map l hl
  rw [hA] at hA'
  rw [hA, Category.comp_id] at hk
  obtain ⟨q, hq⟩ := homMk_surjective (homMk q₀ ≫ homMk (h.component s))
  have hA'M ⦃s t : S _⦋0⦌⦄ (e : Edge s t) (he : e.edge ∈ M) : (e.map A').IsCoCartesian p :=
    (hN'' e he).of_comp_eq_comp (hh s) (hh t) (h.homMk_component_naturality e)
  refine ⟨A', k, q, hA', hk, fun t ↦ ?_, hA'M, by rw [hq, Category.assoc, hhk, hq₀]⟩
  have ht : p.app _ (A'.app _ t) = t := by
    rw [← NatTrans.comp_app_apply, hA']
    rfl
  have := hp.isCardinalCompact_of_isCoCartesian (hN' t) (s := t)
    (z := ⟨A'.app _ t, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by rw [ht]; simp)⟩) (f := h.component t)
    ((hh t).isCoCartesian p)
  exact ⟨t, _, rfl, this⟩

/-- **Sections with compact values.** Let `A` be a section of `p` which sends the edges of `M` to
coCartesian edges, and `c ⟶ A s` a map from a compact object of a fiber. Then there are a section
`A'` with compact values which sends the edges of `M` to coCartesian edges, and a map `A' ⟶ A` over
`S`, such that `c ⟶ A s` factors through `A' s`. -/
theorem HasAccessibleFibers.exists_compact_section (hp : HasAccessibleFibers κ p)
    (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) [IsLocallySmall.{w} S] [Small.{w} (S _⦋0⦌)]
    (hS : HasCardinalLT S.N κ) {A : S ⟶ X} (hA : A ≫ p = 𝟙 S) {M : Set (S _⦋1⦌)}
    (hM₀ : ∀ s, S.σ 0 s ∈ M)
    (hM : ∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t), e.edge ∈ M → (e.map A).IsCoCartesian p)
    (s : S _⦋0⦌) {c : X _⦋0⦌} (hc : IsFiberwiseCompact κ p c) (f : Edge c (A.app _ s)) :
    ∃ (A' : S ⟶ X) (k : Homotopy A' A) (q : Edge c (A'.app _ s)), A' ≫ p = 𝟙 S ∧
      k.h ≫ p = fst _ _ ∧ (∀ t, IsFiberwiseCompact κ p (A'.app _ t)) ∧
      (∀ ⦃s t : S _⦋0⦌⦄ (e : Edge s t), e.edge ∈ M → (e.map A').IsCoCartesian p) ∧
      homMk q ≫ homMk (k.component s) = homMk f := by
  obtain ⟨Y, π, _, j, E, g, hπ, hj, hp', hg, _, _⟩ := hp.exists_isStrictCompactEmbedding hκ hκ'
  have : InnerFibration π := (CategoricalFibration.of_rlp_monomorphisms hπ).toInnerFibration
  have : CoCartesianFibration π :=
    { exists_isCoCartesian_lift := fun {x z} e ↦
        have ⟨x', f, hf⟩ := Edge.exists_lift_of_rlp hπ e
        ⟨x', f, f.isCoCartesian_of_rlp hπ, hf⟩ }
  have hjπ (x : X _⦋0⦌) : π.app _ (j.app _ x) = x := by
    rw [← NatTrans.comp_app_apply, hj]
    rfl
  obtain ⟨A', k, q, hA', hk, hA'c, hA'M, hq⟩ := hg.exists_compact_section hp' hκ hκ' hS
    (A := A ≫ j) (by rw [Category.assoc, reassoc_of% hj, hA]) hM₀ (fun s t e he ↦ by
      refine ((e.map (A ≫ j)).isCoCartesian_of_rlp hπ).comp (.of_edge_eq (hM e he) ?_)
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, Category.assoc,
        hj, Category.comp_id]) s (c := j.app _ c)
    ((isFiberwiseCompact_comp_iff_of_rlp κ hπ _).2 (by rwa [hjπ])) (f.map j)
  let K : Homotopy (A' ≫ π) A := Homotopy.mk' (k.h ≫ π) (by rw [k.h₀_assoc])
    (by rw [k.h₁_assoc, Category.assoc, hj, Category.comp_id])
  refine ⟨A' ≫ π, K, (q.map π).ofEq (hjπ c) rfl, by rw [Category.assoc, hA'], ?_, fun t ↦ ?_,
    fun s t e he ↦ ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans hk
  · exact (isFiberwiseCompact_comp_iff_of_rlp κ hπ _).1 (hA'c t)
  · obtain ⟨z, u, hu, hue⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p)
      (((e.map A').map π).map p)
    obtain ⟨z', u', hu', hue'⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := π) u
    refine (hA'M e he).map_of_comp hu' (.of_edge_eq hu hue'.symm) ?_
    rw [Edge.map_edge, NatTrans.comp_app_apply, ← Edge.map_edge u' π, hue', ← Edge.map_edge, hue]
    rfl
  · have h := congrArg (mapHomotopyCategory π).map hq
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at h
    refine homMk_comp_homMk_eq_of_edge_eq (Edge.ofEq_edge _ (hjπ c) rfl).symm ?_ ?_ h
    · rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
        Category.assoc]
      rfl
    · rw [Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, hj]
      rfl

end SSet
