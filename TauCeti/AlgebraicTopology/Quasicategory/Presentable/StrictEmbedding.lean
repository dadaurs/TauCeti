/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseCompact
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalProduct
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.StrictLift
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PresentationInduction
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactEmbedding
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseEmbedding
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseTrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Recognition
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.InfiniteSpine
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Strict compact embeddings

Let `p : X ⟶ S` be a coCartesian fibration with `κ`-accessible fibres over a small base. By
`SSet.HasAccessibleFibers.exists_embedding`, the quasicategory `X` embeds fully faithfully into a
`κ`-accessible quasicategory `E`. After replacing `X` by the source `Y` of a trivial fibration
`Y ⟶ X`, we can choose the embedding `g : Y ⟶ E` such that diagrams in `E` whose vertices are in
the image of `g` lift strictly to `Y`, relative to any simplicial subset.

## Main definitions

* `SSet.IsStrictCompactEmbedding κ p g`: the functor `g` admits strict lifts, sends the fibrewise
  compact objects to compact objects, and preserves the `κ`-filtered colimits of the fibres and the
  sequential colimits of compact objects of the fibres.

## Main results

* `SSet.HasAccessibleFibers.exists_isStrictCompactEmbedding`

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.4.2.18.
-/

public section

universe w u

open CategoryTheory Limits MorphismProperty Opposite Simplicial

namespace SSet

variable {X S E : SSet.{u}} (κ : Cardinal.{w}) (p : X ⟶ S) (g : X ⟶ E)

/-- The functor `g` out of the total space of `p` lifts strictly against monomorphisms, for
diagrams whose vertices are in its image. It sends the fibrewise compact objects to `κ`-compact
objects, and it preserves the `κ`-filtered colimits of the fibres and the sequential colimits of
`κ`-compact objects of the fibres. -/
structure IsStrictCompactEmbedding [InnerFibration p] : Prop where
  isFullyFaithful : IsFullyFaithful g
  exists_lift {K L : SSet.{u}} (i : K ⟶ L) [Mono i] {a : K ⟶ X} {b : L ⟶ E} (hab : a ≫ g = i ≫ b)
    (hb : ∀ v : L _⦋0⦌, ∃ x, g.app _ x = b.app _ v) : ∃ l : L ⟶ X, i ≫ l = a ∧ l ≫ g = b
  isCardinalCompact_app (x : X _⦋0⦌) (hx : IsFiberwiseCompact κ p x) :
    IsCardinalCompact (g.app _ x) κ
  isColimitCocone_comp {s : S _⦋0⦌} {K : SSet.{u}} [K.Quasicategory]
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    {φ : join K Δ[0] ⟶ (fiber p s : SSet)} (hφ : IsColimitCocone φ) :
    IsColimitCocone (φ ≫ (fiber p s).ι ≫ g)
  isColimitCocone_comp_of_infiniteSpine {s : S _⦋0⦌}
    {φ : join infiniteSpine Δ[0] ⟶ (fiber p s : SSet)} (hφ : IsColimitCocone φ)
    (h : ∀ k, IsCardinalCompact ((join.inl _ _ ≫ φ).app _ k) κ) :
    IsColimitCocone (φ ≫ (fiber p s).ι ≫ g)

variable {κ}

/-- All values of a colimit cocone of a `κ`-small diagram of `κ`-compact objects are
`κ`-compact. -/
theorem IsColimitCocone.isCardinalCompact_app {K C : SSet.{u}} [C.Quasicategory]
    [C.HasCardinalFilteredColimits κ] (hκ : κ.IsRegular) (hK : HasCardinalLT K.N κ)
    {φ : join K Δ[0] ⟶ C} (hφ : IsColimitCocone φ)
    (h : ∀ k, IsCardinalCompact ((join.inl _ _ ≫ φ).app _ k) κ) (v : (join K Δ[0]) _⦋0⦌) :
    IsCardinalCompact (φ.app _ v) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  obtain ⟨k, rfl⟩ | ⟨y, rfl⟩ := join.exists_eq_inl_or_inr v
  · exact h k
  · have := IsCardinalCompact.of_isColimit hK h hφ
    rw [coslice.π_app, Equiv.apply_symm_apply] at this
    have hy : y = yonedaEquiv (𝟙 Δ[0]) := yonedaEquiv.symm.injective
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rwa [hy, ← yonedaEquiv_comp, Category.id_comp, ← yonedaEquiv_comp]

/-- **The strict embedding theorem.** Let `p : X ⟶ S` be a coCartesian fibration with
`κ`-accessible fibres over a small base. There are a trivial fibration `π : Y ⟶ X` with a section
and a strict compact embedding of `Y` into a `κ`-accessible quasicategory with small colimits. -/
theorem HasAccessibleFibers.exists_isStrictCompactEmbedding {X S : SSet.{w + 1}} {p : X ⟶ S}
    [CoCartesianFibration p] (hp : HasAccessibleFibers κ p) (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) [S.Quasicategory] [S.IsStrictSegal] [IsLocallySmall.{w} S]
    [Small.{w} (S _⦋0⦌)] :
    ∃ (Y : SSet.{w + 1}) (π : Y ⟶ X) (_ : CoCartesianFibration (π ≫ p)) (c : X ⟶ Y)
      (E : QCat.{w + 1}) (g : Y ⟶ E.obj), (monomorphisms SSet.{w + 1}).rlp π ∧ c ≫ π = 𝟙 X ∧
        HasAccessibleFibers κ (π ≫ p) ∧ IsStrictCompactEmbedding κ (π ≫ p) g ∧
        IsCardinalAccessible E.obj κ ∧ HasColimitsOfSize.{w, w + 1} E.obj := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨E, G, hE, hE', hG₁, hG₂, hG₃, hG₄⟩ := hp.exists_embedding hκ
  let Y := pullback G (isomSource E.obj)
  let π : Y ⟶ X := pullback.fst _ _
  let g : Y ⟶ E.obj := pathTarget G
  have hπ : (monomorphisms SSet.{w + 1}).rlp π := rlp_pathSource G
  have : InnerFibration π := (CategoricalFibration.of_rlp_monomorphisms hπ).toInnerFibration
  have : CoCartesianFibration π :=
    { exists_isCoCartesian_lift := fun {x z} e ↦
        have ⟨x', f, hf⟩ := Edge.exists_lift_of_rlp hπ e
        ⟨x', f, f.isCoCartesian_of_rlp hπ, hf⟩ }
  have hπg : EquivalentFunctors (π ≫ G) g := by
    obtain ⟨H, hH⟩ := exists_homotopy_pathTarget G
    refine EquivalentFunctors.iff_exists_edge.2 ⟨(ihomEdgeEquiv _ _).symm H, ?_⟩
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun z ↦ ?_
    have h := hH z
    rwa [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] at h
  have hsq : CommSq (initial.to Y) (initial.to X) π (𝟙 X) := ⟨initialIsInitial.hom_ext _ _⟩
  have := hπ (initial.to X) (.infer_property _)
  have hp' := hp.comp_of_rlp hπ
  have hF (s : S _⦋0⦌) := fiber.isCategoricalEquivalence_map_of_rlp (p := p) hπ s
  -- It suffices to compare with the composite of `π` and `G`.
  have key {K : SSet.{w + 1}} {s : S _⦋0⦌} (φ : join K Δ[0] ⟶ (fiber (π ≫ p) s : SSet))
      (h : IsColimitCocone (φ ≫ fiber.map (q' := p) π rfl s) →
        IsColimitCocone ((φ ≫ fiber.map (q' := p) π rfl s) ≫ (fiber p s).ι ≫ G))
      (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ (fiber (π ≫ p) s).ι ≫ g) := by
    have h₁ := h (((hF s).isColimitCocone_comp_iff φ).2 hφ)
    rw [Category.assoc, fiber.map_ι_assoc] at h₁
    obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1
      (hπg.comp_left (φ ≫ (fiber (π ≫ p) s).ι))
    rw [← Category.assoc]
    refine (isColimitCocone_iff_of_isEquivalence ha).1 ?_
    rwa [Category.assoc]
  refine ⟨Y, π, inferInstance, hsq.lift, E, g, hπ, hsq.fac_right, hp', ⟨?_, ?_, ?_, ?_, ?_⟩,
    hE, hE'⟩
  · exact ⟨fun x y ↦
      have := isWeakHomotopyEquivalence_map_pathTarget G x y (hG₂ _ _)
      modelCategoryQuillen.weakEquivalence_of_isWeakHomotopyEquivalence _⟩
  · intro K L i _ a b hab hb
    exact exists_lift_pathTarget G hG₂ i hab hb
  · intro x hx
    have := hG₁ _ ((isFiberwiseCompact_comp_iff_of_rlp κ hπ x).1 hx)
    obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1 hπg
    have hb := (ha.map (evalAt x _)).isCardinalCompact_iff (κ := κ)
    simp only [evalAt_app_ihomObj₀Equiv_symm] at hb
    exact hb.1 this
  · intro s K _ _ _ φ hφ
    refine key φ (fun h ↦ ?_) hφ
    have h' := hG₄ (hp.isCompactColimit h)
    rwa [← isColimitCocone_iff, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
      join.map_id, Category.id_comp, Category.id_comp, Equiv.apply_symm_apply,
      Category.assoc] at h'
  · intro s φ hφ hk
    refine key φ (fun h ↦ ?_) hφ
    have hK := infiniteSpine.hasCardinalLT_N.{w, w + 1} hκ'
    have hk' (k) : IsCardinalCompact ((join.inl _ _ ≫ φ ≫ fiber.map (q' := p) π rfl s).app _ k)
        κ := by
      rw [← Category.assoc, NatTrans.comp_app_apply]
      exact ((hF s).isCardinalCompact_iff _ κ).2 (hk k)
    obtain ⟨φ', hφ'⟩ : ∃ φ' : join infiniteSpine Δ[0] ⟶
        X.fullEnhancedSubcategory (IsFiberwiseCompact κ p), φ' ≫ Subcomplex.ι _ =
          (φ ≫ fiber.map (q' := p) π rfl s) ≫ (fiber p s).ι := by
      refine ⟨Subcomplex.lift _ ((range_le_fullEnhancedSubcategory_iff _ _).2 fun v ↦ ?_),
        Subcomplex.lift_ι _ _⟩
      refine ⟨s, (φ ≫ fiber.map (q' := p) π rfl s).app _ v, rfl, ?_⟩
      have := hp.isCardinalAccessible s
      have := IsCardinalAccessible.hasCardinalFilteredColimits (C := (fiber p s : SSet)) (κ := κ)
      exact h.isCardinalCompact_app hκ hK hk' v
    have h' := hp.isColimitCocone_infiniteSpine h
    rw [← hφ'] at h'
    have h'' := IsColimitCocone.comp_of_preservesCardinalSmallColimits
      (isColimitCocone_of_comp_fullEnhancedSubcategory_ι _ _ h') hK (Subcomplex.ι _ ≫ G)
    rwa [← Category.assoc, hφ', Category.assoc] at h''

end SSet
