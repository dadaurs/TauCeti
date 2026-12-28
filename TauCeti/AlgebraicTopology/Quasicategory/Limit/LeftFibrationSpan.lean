/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LeftFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pullback

/-!
# Pushouts from left fibrations over a common base

Let `F`, `G` and `H` be left fibrations over a quasicategory `S` with initial vertices, and let
`G ⟶ F` and `H ⟶ F` be maps over `S`. If `G ⟶ F` is a left fibration and `G ×_F H` has an initial
vertex, then this vertex gives a pushout in `S`
(`SSet.coslice.isColimitCocone_horn₂₀_of_leftFibration_comp`). Compared with
`SSet.coslice.isColimitCocone_horn₂₀_of_leftFibration`, only one of the two maps to `F` has to be a
left fibration. So a strict pushout is a homotopy pushout as soon as one leg is a cofibration.

## Main results

* `SSet.LeftFibration.isInitialVertex_iff`: a fibrewise weak homotopy equivalence between left
  fibrations preserves and reflects initial vertices.
* `SSet.coslice.isColimitCocone_horn₂₀_of_leftFibration_comp`: pushouts.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.1.2.5 and 4.4.4.5, and §4.4.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial SSet.modelCategoryQuillen

namespace SSet

variable {S X Y : SSet.{u}}

/-- A fibrewise weak homotopy equivalence between left fibrations preserves and reflects initial
vertices. -/
theorem LeftFibration.isInitialVertex_iff {p : X ⟶ S} {q : Y ⟶ S} [LeftFibration p]
    [LeftFibration q] {f : X ⟶ Y} (hf : f ≫ q = p)
    (h : ∀ s : S _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map f hf s)) (x : X _⦋0⦌) :
    X.IsInitialVertex x ↔ Y.IsInitialVertex (f.app _ x) := by
  obtain ⟨T, i, a, b, hia, hib, -, ha, -, hb⟩ := exists_trivial_graph_factorization hf h
  have h₁ : a.app _ (i.app _ x) = x := ConcreteCategory.congr_hom (NatTrans.congr_app hia _) x
  have h₂ : b.app _ (i.app _ x) = f.app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hib _) x
  rw [← h₂, isInitialVertex_app_iff_of_rlp_monomorphisms hb,
    ← isInitialVertex_app_iff_of_rlp_monomorphisms ha, h₁]

namespace coslice

variable {F G H T : SSet.{u}} [Quasicategory S]

/-- **Pushout cocones from left fibrations over a base.** This is
`SSet.coslice.isColimitCocone_horn₂₀_of_leftFibration`, where instead of the map `h : H ⟶ F` only
its composite with `q : F ⟶ S` has to be a left fibration. -/
theorem isColimitCocone_horn₂₀_of_leftFibration_comp (q : F ⟶ S) [LeftFibration q] (g : G ⟶ F)
    [LeftFibration g] (h : H ⟶ F) [LeftFibration (h ≫ q)] {t₁ : T ⟶ G} {t₂ : T ⟶ H}
    (sq : IsPullback t₁ t₂ g h) {σ : join (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ F}
    (hσ : F.IsInitialVertex
      (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ join.inl _ _ ≫ σ)))
    {β : join Δ[0] Δ[0] ⟶ G} (hβ : G.IsInitialVertex (yonedaEquiv (join.inl _ _ ≫ β)))
    (hβ' : β ≫ g = join.map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 _) ≫ σ)
    {γ : join Δ[0] Δ[0] ⟶ H} (hγ : H.IsInitialVertex (yonedaEquiv (join.inl _ _ ≫ γ)))
    (hγ' : γ ≫ h = join.map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) (𝟙 _) ≫ σ)
    {t : Δ[0] ⟶ T} (ht : T.IsInitialVertex (yonedaEquiv t)) (ht₁ : t ≫ t₁ = join.inr _ _ ≫ β)
    (ht₂ : t ≫ t₂ = join.inr _ _ ≫ γ) : IsColimitCocone (σ ≫ q) := by
  obtain ⟨H', i, a, b, hia, hib, hba, ha, -, _⟩ :=
    LeftFibration.exists_graph_factorization (p := h ≫ q) (q := q) (f := h) rfl
  have : LeftFibration a := ⟨by
    rw [leftFibrations_eq_rlp]
    exact antitone_rlp (leftHornInclusions_le_J.trans J_le_monomorphisms) _ ha⟩
  have hi : i ≫ b ≫ q = h ≫ q := by rw [reassoc_of% hib]
  -- `i` is a fibrewise weak homotopy equivalence, as a section of a trivial fibration.
  have hw (s : S _⦋0⦌) : IsWeakHomotopyEquivalence (fiber.map i hi s) := by
    have ha' := isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map a hba.symm s) ha)
    have h' : fiber.map i hi s ≫ fiber.map a hba.symm s = 𝟙 _ := by
      rw [← cancel_mono (fiber (h ≫ q) s).ι]
      simp [hia]
    have : IsWeakHomotopyEquivalence (fiber.map i hi s ≫ fiber.map a hba.symm s) := by
      rw [h']
      infer_instance
    exact .of_postcomp _ (fiber.map a hba.symm s)
  let k : T ⟶ pullback g b := pullback.lift t₁ (t₂ ≫ i) (by rw [Category.assoc, hib, sq.w])
  have hk₂ : IsPullback k t₂ (pullback.snd g b) i :=
    .of_right (by rwa [pullback.lift_fst, hib]) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback g b)
  let r := pullback.snd g b ≫ b ≫ q
  have : LeftFibration (pullback.snd g b) := .of_isPullback (IsPullback.of_hasPullback g b)
  have : LeftFibration t₂ := .of_isPullback sq
  have hk : k ≫ r = t₂ ≫ h ≫ q := by
    rw [pullback.lift_snd_assoc, Category.assoc, reassoc_of% hib]
  -- So is its base change along the left fibration `pullback.snd g b`.
  have hw' (s : S _⦋0⦌) : IsWeakHomotopyEquivalence (fiber.map k hk s) := by
    have := hw s
    have : LeftFibration (fiber.map (pullback.snd g b) (rfl : _ = r) s) :=
      .of_isPullback (fiber.isPullback_map _ _ _)
    have := LeftFibration.fibration_of_kanComplex (fiber.map (pullback.snd g b) (rfl : _ = r) s)
    refine isWeakHomotopyEquivalence_fst_of_isPullback (w := fiber.map i hi s)
      (snd := fiber.map t₂ rfl s) (p := fiber.map (pullback.snd g b) (rfl : _ = r) s) ?_
    refine .of_right (h₁₂ := (fiber r s).ι) (h₂₂ := (fiber (b ≫ q) s).ι) (v₁₃ := pullback.snd g b)
      ?_ ?_ (fiber.isPullback_map _ _ _)
    · rw [fiber.map_ι, fiber.map_ι]
      exact (fiber.isPullback_map t₂ rfl s).paste_horiz hk₂
    · rw [← cancel_mono (fiber (b ≫ q) s).ι]
      simp [hk₂.w]
  refine isColimitCocone_horn₂₀_of_leftFibration q g b (IsPullback.of_hasPullback g b) hσ hβ hβ'
    (γ := γ ≫ i) ?_ (by rw [Category.assoc, hib, hγ']) (t := t ≫ k) ?_ ?_ ?_
  · rw [← Category.assoc, yonedaEquiv_comp]
    exact (LeftFibration.isInitialVertex_iff hi hw _).1 hγ
  · rw [yonedaEquiv_comp]
    exact (LeftFibration.isInitialVertex_iff hk hw' _).1 ht
  · rw [Category.assoc, pullback.lift_fst, ht₁]
  · rw [Category.assoc, pullback.lift_snd, reassoc_of% ht₂]

end coslice

end SSet
