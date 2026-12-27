/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Rotation
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
public import TauCeti.AlgebraicTopology.Quasicategory.Isom
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.TrivialFibration
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Square
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex

/-!
# Pullback and pushout squares are invariant under equivalences

Let `C` be a quasicategory. An equivalence in `Fun(Δ[1] ⊗ Δ[1], C)` between two squares transports
the properties of being a pushout, a pullback and a fibre square. So the fibre squares form a full
subcategory which is closed under equivalences, and the functor `SSet.fiberSquares.fiber` is a
categorical fibration. If looping is an equivalence on `C`, then it is a trivial fibration.

## Main results

* `SSet.rlp_monomorphisms_of_isCatEquiv`: a categorical fibration which is a categorical
  equivalence is a trivial fibration.
* `SSet.isPushoutSquare_iff_of_isEquivalence`, `SSet.isPullbackSquare_iff_of_isEquivalence`:
  invariance of pushout and pullback squares.
* `SSet.categoricalFibration_fullEnhancedSubcategory_ι`: the inclusion of a full subcategory which
  is closed under equivalences is a categorical fibration.
* `SSet.fiberSquares.rlp_fiber`: if looping is an equivalence, then every family of edges is the
  family of fibres of a family of fibre squares, and this family extends along monomorphisms.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open Opposite MorphismProperty

namespace SSet

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- A categorical fibration which is a categorical equivalence is a trivial fibration. -/
theorem rlp_monomorphisms_of_isCatEquiv (p : C ⟶ D) [CategoricalFibration p]
    (hp : IsCatEquiv p) : (monomorphisms SSet.{u}).rlp p := by
  have : (mapHomotopyCategory p).EssSurj :=
    (essSurj_mapHomotopyCategory_iff p).2 fun y ↦ hp.exists_isEquivalence y
  exact rlp_monomorphisms_of_isWeakHomotopyEquivalence_rightMappingSpace_map p
    hp.isWeakHomotopyEquivalence_rightMappingSpace_map
    (CategoricalFibration.surjective_app_zero_of_essSurj p)

omit [Quasicategory C] in
/-- The inclusion of a full subcategory which is closed under equivalences is a categorical
fibration. -/
theorem categoricalFibration_fullEnhancedSubcategory_ι (P : C _⦋0⦌ → Prop)
    (hP : ∀ {x y : C _⦋0⦌} (e : Edge x y), e.IsEquivalence → P x → P y) :
    CategoricalFibration (C.fullEnhancedSubcategory P).ι where
  exists_isEquivalence_lift x₀ y₁ e he := by
    have h₀ := (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 x₀.property
    have h₁ := hP e he h₀
    let x₁ : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌ :=
      ⟨y₁, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 h₁⟩
    let e' : Edge x₀ x₁ := .mk ⟨e.edge, (Edge.mem_fullEnhancedSubcategory_obj_iff _ e).2 ⟨h₀, h₁⟩⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
    exact ⟨x₁, e', (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P e').1 he, rfl⟩

/-- Pushout squares are preserved and reflected by trivial fibrations. -/
lemma isPushoutSquare_comp_iff_of_rlp {C D : SSet.{u}} (τ : Δ[1] ⊗ Δ[1] ⟶ C) {f : C ⟶ D}
    (hf : (monomorphisms SSet.{u}).rlp f) : IsPushoutSquare (τ ≫ f) ↔ IsPushoutSquare τ :=
  (isPushoutSquare_comp_iff_isColimit _ _).trans
    ((coslice.isColimit_map_iff_of_rlp hf _ _).trans (isPushoutSquare_iff _).symm)

/-- Pullback squares are preserved and reflected by trivial fibrations. -/
lemma isPullbackSquare_comp_iff_of_rlp {C D : SSet.{u}} (τ : Δ[1] ⊗ Δ[1] ⟶ C) {f : C ⟶ D}
    (hf : (monomorphisms SSet.{u}).rlp f) : IsPullbackSquare (τ ≫ f) ↔ IsPullbackSquare τ := by
  rw [square.isPullbackSquare_iff_isPushoutSquare_op,
    square.isPullbackSquare_iff_isPushoutSquare_op τ,
    Functor.map_comp, ← Category.assoc,
    isPushoutSquare_comp_iff_of_rlp _ ((rlp_monomorphisms_opFunctor_map_iff f).2 hf)]

/-- Pushout squares are invariant under equivalences of squares. -/
theorem isPushoutSquare_iff_of_isEquivalence {σ τ : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌}
    (e : Edge σ τ) (he : e.IsEquivalence) :
    IsPushoutSquare (ihomObj₀Equiv _ C σ) ↔ IsPushoutSquare (ihomObj₀Equiv _ C τ) := by
  obtain ⟨H, h₀, h₁⟩ := exists_isom_factorization_of_isEquivalence e he
  rw [h₀, h₁, isPushoutSquare_comp_iff_of_rlp _ (isom.rlp_evalAt 0),
    isPushoutSquare_comp_iff_of_rlp _ (isom.rlp_evalAt 1)]

/-- Pullback squares are invariant under equivalences of squares. -/
theorem isPullbackSquare_iff_of_isEquivalence {σ τ : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌}
    (e : Edge σ τ) (he : e.IsEquivalence) :
    IsPullbackSquare (ihomObj₀Equiv _ C σ) ↔ IsPullbackSquare (ihomObj₀Equiv _ C τ) := by
  obtain ⟨H, h₀, h₁⟩ := exists_isom_factorization_of_isEquivalence e he
  rw [h₀, h₁, isPullbackSquare_comp_iff_of_rlp _ (isom.rlp_evalAt 0),
    isPullbackSquare_comp_iff_of_rlp _ (isom.rlp_evalAt 1)]

/-- Fibre squares are invariant under equivalences of squares. -/
theorem isFiberSq_iff_of_isEquivalence {σ τ : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌}
    (e : Edge σ τ) (he : e.IsEquivalence) :
    IsFiberSq (ihomObj₀Equiv _ C σ) ↔ IsFiberSq (ihomObj₀Equiv _ C τ) := by
  have h := isZeroVertex_iff_of_isEquivalence
    (e.map (evalAt ((square.inclFst 1).app _ (stdSimplex.const 1 0 _)) C)) (he.map _)
  rw [square.evalAt_inclFst_app, square.evalAt_inclFst_app] at h
  exact ⟨fun hσ ↦ ⟨h.1 hσ.isZeroVertex,
      (isPullbackSquare_iff_of_isEquivalence e he).1 hσ.isPullbackSquare⟩,
    fun hτ ↦ ⟨h.2 hτ.isZeroVertex,
      (isPullbackSquare_iff_of_isEquivalence e he).2 hτ.isPullbackSquare⟩⟩

namespace fiberSquares

/-- The functor taking a fibre square to its edge from `(0, 0)` to `(1, 0)` is a categorical
fibration. -/
instance categoricalFibration_fiber : CategoricalFibration (fiber C) := by
  have : CategoricalFibration (fiberSquares C).ι := by
    rw [fiberSquares_def]
    exact categoricalFibration_fullEnhancedSubcategory_ι _ fun e he ↦
      (isFiberSq_iff_of_isEquivalence e he).1
  have : Mono (square.inclFst.{u} 0) := inferInstance
  have : CategoricalFibration ((pre (square.inclFst.{u} 0)).app C) := inferInstance
  rw [fiber_def]
  infer_instance

/-- If looping is an equivalence, then every family of edges is a family of fibres, extending a
prescribed one along a monomorphism. -/
theorem rlp_fiber (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hΩ : IsCatEquiv (loopSquares.loop C)) : (monomorphisms SSet.{u}).rlp (fiber C) :=
  rlp_monomorphisms_of_isCatEquiv _ (isCatEquiv_fiber h₀ hC hΩ)

end fiberSquares

end SSet
