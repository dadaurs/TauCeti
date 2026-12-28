/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Filtration
public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.StrictCriterion

/-!
# The three boundary tests for a countable filtration

In the proof of Liu–Zheng Theorem 5.1, the extension on each new stage
is compared with the input on the bottom stage alone. We need such a
comparison only in dimensions zero and one, and only existence over
the parameter boundary in dimension two. We prove this suffices for
restriction to be a trivial fibration at the union, without invoking the
Joyal model structure.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 1.9 and the proof of Theorem 5.1.
-/

public section

open CategoryTheory Simplicial MonoidalClosed MorphismProperty

universe u

namespace SSet

open diagramCore

variable {M L K Q : SSet.{u}}

/-- For each of the three tests, extend relative to the parameter boundary.
In dimensions zero and one, compare only after restriction to `M`. -/
@[expose]
def ExtendsDiagramsOnSubcomplex (i : M ⟶ L) (f : L ⟶ K) (Q : SSet.{u}) : Prop :=
  ∀ (l : ℕ), l ≤ 2 → ∀ (v : L ⟶ (ihom Δ[l]).obj Q)
    (a : K ⟶ (ihom (∂Δ[l] : SSet)).obj Q), v ≫ (pre ∂Δ[l].ι).app Q = f ≫ a →
    ∃ u : K ⟶ (ihom Δ[l]).obj Q, u ≫ (pre ∂Δ[l].ι).app Q = a ∧
      (l < 2 → ∃ H : Δ[1] ⟶ ((ihom M).obj ((ihom Δ[l]).obj Q)).core,
        stdSimplex.δ 1 ≫ H = vertex (i ≫ v) ∧ stdSimplex.δ 0 ≫ H = vertex ((i ≫ f) ≫ u) ∧
        H ≫ core.map ((ihom M).map ((pre ∂Δ[l].ι).app Q)) =
          stdSimplex.isTerminalObj₀.from _ ≫ vertex ((i ≫ f) ≫ a))

/-- Pass from a relative comparison on the initial stage to the three tests
on the composite. Only the first inclusion needs to be a monomorphism. -/
theorem ExtendsDiagramsOnSubcomplex.isEquivalence [Q.Quasicategory]
    {i : M ⟶ L} [Mono i] {f : L ⟶ K} (h : ExtendsDiagramsOnSubcomplex i f Q)
    (hi : ∀ (D : SSet.{u}) [D.Quasicategory],
      (hoFunctor.map ((pre i).app D)).toFunctor.IsEquivalence) :
    (hoFunctor.map ((pre (i ≫ f)).app Q)).toFunctor.IsEquivalence := by
  have lift (l : ℕ) : HasLiftingProperty i ((pre ∂Δ[l].ι).app Q) :=
    (rlp_monomorphisms_pre_app_iff _ _).mp (rlp_monomorphisms_pre_app_of_isEquivalence i hi Q) l
  have hl (l : ℕ) (hl : l < 2) : ExtendsDiagramsUpToEquivalence (i ≫ f) ∂Δ[l].ι Q := by
    intro v a e
    have := lift l
    have sq : CommSq v i ((pre ∂Δ[l].ι).app Q) (f ≫ a) :=
      ⟨by rw [e, Category.assoc]⟩
    obtain ⟨u, hu, hH⟩ := h l hl.le sq.lift a sq.fac_right
    obtain ⟨H, h₀, h₁, he⟩ := hH hl
    exact ⟨u, hu, H, by rw [h₀, sq.fac_left], h₁, he⟩
  refine (isEquivalence_hoFunctor_map_pre_app_iff _ _).mpr
    ⟨hl 0 (by decide), hl 1 (by decide), fun v a e ↦ ?_⟩
  have := lift 2
  have sq : CommSq v i ((pre ∂Δ[2].ι).app Q) (f ≫ a) := ⟨by rw [e, Category.assoc]⟩
  obtain ⟨u, hu, -⟩ := h 2 le_rfl sq.lift a sq.fac_right
  exact ⟨u, hu⟩

/-- The first stage includes into every finite stage by a categorical equivalence. -/
theorem isEquivalence_hoFunctor_map_pre_app_filtration (W : ℕ →o K.Subcomplex)
    (step : ∀ (n : ℕ) (D : SSet.{u}) [D.Quasicategory],
      ExtendsDiagramsOnSubcomplex (Subcomplex.homOfLE (W.monotone (Nat.zero_le n)))
        (Subcomplex.homOfLE (W.monotone n.le_succ)) D)
    (n : ℕ) (Q : SSet.{u}) [Q.Quasicategory] :
    (hoFunctor.map
      ((pre (Subcomplex.homOfLE (W.monotone (Nat.zero_le n)))).app Q)).toFunctor.IsEquivalence := by
  induction n generalizing Q with
  | zero =>
    rw [Subcomplex.homOfLE_refl, pre_id, NatTrans.id_app, hoFunctor.map_id]
    change (𝟭 (hoFunctor.obj ((ihom (W 0 : SSet)).obj Q))).IsEquivalence
    infer_instance
  | succ n ih => exact (step n Q).isEquivalence ih

/-- For an exhaustive filtration the three boundary tests at each successor
stage suffice for the unrestricted lifting property at the union. -/
theorem rlp_monomorphisms_pre_app_of_filtration_boundary (W : ℕ →o K.Subcomplex)
    (hW : ⨆ n, W n = ⊤)
    (step : ∀ (n : ℕ) (D : SSet.{u}) [D.Quasicategory],
      ExtendsDiagramsOnSubcomplex (Subcomplex.homOfLE (W.monotone (Nat.zero_le n)))
        (Subcomplex.homOfLE (W.monotone n.le_succ)) D)
    (Q : SSet.{u}) [Q.Quasicategory] :
    (monomorphisms SSet.{u}).rlp ((pre (W 0).ι).app Q) := by
  apply rlp_monomorphisms_pre_app_of_filtration W hW
  intro n l v a e
  let i := Subcomplex.homOfLE (W.monotone (Nat.zero_le n))
  let f := Subcomplex.homOfLE (W.monotone n.le_succ)
  have h := rlp_monomorphisms_pre_app_of_isEquivalence (i ≫ f)
    (isEquivalence_hoFunctor_map_pre_app_filtration W step (n + 1)) Q
  have := (rlp_monomorphisms_pre_app_iff _ _).mp h l
  have sq : CommSq (i ≫ v) (i ≫ f) ((pre ∂Δ[l].ι).app Q) a :=
    ⟨by rw [Category.assoc, Category.assoc, e]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end SSet
