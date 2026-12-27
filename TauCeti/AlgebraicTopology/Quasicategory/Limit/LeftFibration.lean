/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Coproduct
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout

/-!
# Coproducts and pushouts from left fibrations

A vertex `x` of a quasicategory `S` corepresents a left fibration `q : F ⟶ S` when `F` has an
initial vertex over `x`. Limits of left fibrations detect colimits of the vertices that corepresent
them:

* let `F i ⟶ S` be left fibrations with initial vertices over `x i`; if their fibre product over `S`
  has an initial vertex, then the vertices `x i` have a coproduct in `S`;
* let `F ⟶ S` be a left fibration with initial vertex `a`, and let `G ⟶ F` and `H ⟶ F` be left
  fibrations with initial vertices `b` and `c`; if `G ×_F H` has an initial vertex, then the span
  formed by the images in `S` of the edges from `a` to the images of `b` and `c` has a pushout.

These are the forms in which strict coproducts and strict pushouts of simplicial categories, whose
corepresented left fibrations are strict limits, give colimits in the simplicial nerve. In both
cases the cocones in `S` are compared with the fibre product through the coslices under the initial
vertices, by trivial fibrations.

## Main results

* `SSet.coslice.exists_isColimit_sigma_of_leftFibration`: coproducts.
* `SSet.coslice.exists_isColimit_horn₂₀_of_leftFibration`: pushouts.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.1.2.5 and 4.4.4.5, and §4.4.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {S : SSet.{u}}

/-- A map of fibre products induced by trivial fibrations on the two factors is a trivial
fibration. -/
private lemma rlp_of_isPullback {P P' E₁ E₂ V₁ V₂ T : SSet.{u}} {f₁ : P ⟶ E₁} {f₂ : P ⟶ E₂}
    {m₁ : E₁ ⟶ T} {m₂ : E₂ ⟶ T} (h : IsPullback f₁ f₂ m₁ m₂) {g₁ : P' ⟶ V₁} {g₂ : P' ⟶ V₂}
    {w₁ : V₁ ⟶ T} {w₂ : V₂ ⟶ T} (h' : IsPullback g₁ g₂ w₁ w₂) {n₁ : E₁ ⟶ V₁} {n₂ : E₂ ⟶ V₂}
    (hn₁ : (monomorphisms SSet.{u}).rlp n₁) (hn₂ : (monomorphisms SSet.{u}).rlp n₂)
    (hw₁ : n₁ ≫ w₁ = m₁) (hw₂ : n₂ ≫ w₂ = m₂) {r : P ⟶ P'} (hr₁ : r ≫ g₁ = f₁ ≫ n₁)
    (hr₂ : r ≫ g₂ = f₂ ≫ n₂) : (monomorphisms SSet.{u}).rlp r := by
  intro M N i hi
  have := hn₁ i hi
  have := hn₂ i hi
  refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
  have sq₁ : CommSq (a ≫ f₁) i n₁ (b ≫ g₁) := ⟨by
    rw [Category.assoc, ← hr₁, sq.w_assoc]⟩
  have sq₂ : CommSq (a ≫ f₂) i n₂ (b ≫ g₂) := ⟨by
    rw [Category.assoc, ← hr₂, sq.w_assoc]⟩
  refine { l := h.lift sq₁.lift sq₂.lift ?_, fac_left := ?_, fac_right := ?_ }
  · rw [← hw₁, ← hw₂, sq₁.fac_right_assoc, sq₂.fac_right_assoc, Category.assoc, Category.assoc,
      h'.w]
  · apply h.hom_ext <;> simp
  · apply h'.hom_ext <;> simp [hr₁, hr₂]

namespace coslice

section Coproduct

variable {I : Type u} {F : I → SSet.{u}} (q : ∀ i, F i ⟶ S) [∀ i, LeftFibration (q i)]

/-- **Coproducts from left fibrations.** Let `q i : F i ⟶ S` be left fibrations with initial
vertices `x i`. If the fibre product of the `F i` over `S` has an initial vertex, then the diagram
of the vertices `q i (x i)` has a colimit. -/
theorem exists_isColimit_sigma_of_leftFibration {x : ∀ i, F i _⦋0⦌}
    (hx : ∀ i, (F i).IsInitialVertex (x i))
    (hT : ∃ t, (widePullback S F q).IsInitialVertex t)
    {p : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ S}
    (hp : ∀ i, Sigma.ι _ i ≫ p = yonedaEquiv.symm ((q i).app _ (x i))) :
    ∃ c, IsColimit p c := by
  let x' (i : I) : Δ[0] ⟶ F i := yonedaEquiv.symm (x i)
  have hx' (i : I) : 𝟙 Δ[0] ≫ x' i ≫ q i = Sigma.ι _ i ≫ p := by
    rw [hp, Category.id_comp, yonedaEquiv_symm_comp]
  -- The fibre product over `S` of the coslices under the initial vertices.
  let W := widePullback S (fun i ↦ coslice (x' i)) fun i ↦ π (x' i) ≫ q i
  let u : W ⟶ widePullback S F q :=
    WidePullback.lift (WidePullback.base _) (fun i ↦ WidePullback.π _ i ≫ π (x' i)) fun i ↦ by
      rw [Category.assoc, WidePullback.π_arrow]
  have hu : (monomorphisms SSet.{u}).rlp u := by
    intro M N j hj
    refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
    have (i : I) := (isInitialVertex_iff_rlp_monomorphisms_π (x i)).1 (hx i) j hj
    have sq' (i : I) : CommSq (a ≫ WidePullback.π _ i) j (π (x' i)) (b ≫ WidePullback.π _ i) := ⟨by
      rw [← sq.w_assoc, WidePullback.lift_π, Category.assoc]⟩
    refine { l := WidePullback.lift (b ≫ WidePullback.base _) (fun i ↦ (sq' i).lift) fun i ↦ ?_,
             fac_left := ?_, fac_right := ?_ }
    · rw [(sq' i).fac_right_assoc, Category.assoc, WidePullback.π_arrow]
    · apply WidePullback.hom_ext
      · intro i; simp
      · rw [Category.assoc, WidePullback.lift_base, ← sq.w_assoc, WidePullback.lift_base]
    · apply WidePullback.hom_ext
      · intro i
        rw [Category.assoc, WidePullback.lift_π, WidePullback.lift_π_assoc, (sq' i).fac_right]
      · rw [Category.assoc, WidePullback.lift_base, WidePullback.lift_base]
  -- It also maps to the cocones under the diagram.
  obtain ⟨v, hv, hv'⟩ := exists_sigma_hom (p := p) (WidePullback.base _ : W ⟶ S)
    (fun i ↦ WidePullback.π _ i ≫ map (𝟙 _) (q i) (hx' i)) fun i ↦ by
      rw [Category.assoc, map_π, WidePullback.π_arrow]
  have hv₀ : (monomorphisms SSet.{u}).rlp v := by
    intro M N j hj
    refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
    have (i : I) := rlp_map_of_leftFibration (q i) (x' i) (hx' i) j hj
    have sq' (i : I) : CommSq (a ≫ WidePullback.π _ i) j (map (𝟙 _) (q i) (hx' i))
        (b ≫ sigmaRestrict p i) := ⟨by
      rw [← sq.w_assoc, hv', Category.assoc]⟩
    refine { l := WidePullback.lift (b ≫ π p) (fun i ↦ (sq' i).lift) fun i ↦ ?_,
             fac_left := ?_, fac_right := ?_ }
    · rw [← map_π _ _ (hx' i), (sq' i).fac_right_assoc, Category.assoc, sigmaRestrict_π]
    · apply WidePullback.hom_ext
      · intro i; simp
      · rw [Category.assoc, WidePullback.lift_base, ← sq.w_assoc, hv]
    · apply sigma_hom_ext
      · rw [Category.assoc, hv, WidePullback.lift_base]
      · intro i
        rw [Category.assoc, hv', WidePullback.lift_π_assoc, (sq' i).fac_right]
  simp only [isColimit_iff]
  exact (exists_isInitialVertex_iff_of_rlp hv₀).1 ((exists_isInitialVertex_iff_of_rlp hu).2 hT)

end Coproduct

section Pushout

/-- For a left fibration `q`, cocones under a span in the source are cocones under its image, up to
a trivial fibration. -/
private lemma rlp_map_horn₂₀_of_leftFibration {F : SSet.{u}} (q : F ⟶ S) [LeftFibration q]
    (s : (Λ[2, 0] : SSet.{u}) ⟶ F) {p : (Λ[2, 0] : SSet.{u}) ⟶ S} (h : 𝟙 _ ≫ s ≫ q = p) :
    (monomorphisms SSet.{u}).rlp (map (𝟙 _) q h) := by
  rw [Category.id_comp] at h
  subst h
  rw [← restrictionMap_snd (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) q s]
  refine comp_mem _ _ _
    (rlp_restrictionMap_of_anodyneExtensions anodyneExtensions_horn₂₀_vertex_one q s) ?_
  exact (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (rlp_map_of_leftFibration q _ _)

variable {F G H T : SSet.{u}} [Quasicategory S]

/-- **Pushouts from left fibrations.** Let `q : F ⟶ S` be a left fibration with initial vertex `a`,
and let `g : G ⟶ F` and `h : H ⟶ F` be left fibrations with initial vertices `b` and `c`. If the
fibre product of `G` and `H` over `F` has an initial vertex, then the span in `S` formed by the
images of two edges `a ⟶ g b` and `a ⟶ h c` has a pushout. -/
theorem exists_isColimit_horn₂₀_of_leftFibration (q : F ⟶ S) [LeftFibration q] (g : G ⟶ F)
    [LeftFibration g] (h : H ⟶ F) [LeftFibration h] {a : F _⦋0⦌} (ha : F.IsInitialVertex a)
    {b : G _⦋0⦌} (hb : G.IsInitialVertex b) {c : H _⦋0⦌} (hc : H.IsInitialVertex c)
    {t₁ : T ⟶ G} {t₂ : T ⟶ H} (sq : IsPullback t₁ t₂ g h) (hT : ∃ t, T.IsInitialVertex t)
    (e₁ : Edge a (g.app _ b)) (e₂ : Edge a (h.app _ c)) {p : (Λ[2, 0] : SSet.{u}) ⟶ S}
    (hp₁ : horn₂₀.ι₀₁ ≫ p = yonedaEquiv.symm (q.app _ e₁.edge))
    (hp₂ : horn₂₀.ι₀₂ ≫ p = yonedaEquiv.symm (q.app _ e₂.edge)) :
    ∃ z, IsColimit p z := by
  have : Quasicategory F := quasicategory_of_innerFibration q
  -- The span lifts to `F`, with an initial vertex as its source.
  obtain ⟨s, hs₁, hs₂⟩ := horn₂₀.isPushout.exists_desc (yonedaEquiv.symm e₁.edge)
    (yonedaEquiv.symm e₂.edge) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e₁.src_eq,
        e₂.src_eq])
  have hs : 𝟙 _ ≫ s ≫ q = p := by
    rw [Category.id_comp]
    apply horn₂₀.isPushout.hom_ext
    · rw [reassoc_of% hs₁, hp₁, yonedaEquiv_symm_comp]
    · rw [reassoc_of% hs₂, hp₂, yonedaEquiv_symm_comp]
  have hs₀ : F.IsInitialVertex (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s)) := by
    rwa [hs₁, stdSimplex.δ_comp_yonedaEquiv_symm, e₁.src_eq, Equiv.apply_symm_apply]
  have hb' : 𝟙 Δ[0] ≫ yonedaEquiv.symm b ≫ g = stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s := by
    rw [hs₁, stdSimplex.δ_comp_yonedaEquiv_symm, e₁.tgt_eq, Category.id_comp,
      yonedaEquiv_symm_comp]
  have hc' : 𝟙 Δ[0] ≫ yonedaEquiv.symm c ≫ h = stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s := by
    rw [hs₂, stdSimplex.δ_comp_yonedaEquiv_symm, e₂.tgt_eq, Category.id_comp,
      yonedaEquiv_symm_comp]
  -- The fibre product over `F` of the coslices under `b` and `c`.
  let W := pullback (π (yonedaEquiv.symm b) ≫ g) (π (yonedaEquiv.symm c) ≫ h)
  let u : W ⟶ T := sq.lift (pullback.fst _ _ ≫ π _) (pullback.snd _ _ ≫ π _) (by
    rw [Category.assoc, Category.assoc, pullback.condition])
  have hu : (monomorphisms SSet.{u}).rlp u :=
    rlp_of_isPullback (IsPullback.of_hasPullback _ _) sq
      ((isInitialVertex_iff_rlp_monomorphisms_π b).1 hb)
      ((isInitialVertex_iff_rlp_monomorphisms_π c).1 hc) rfl rfl (sq.lift_fst _ _ _)
      (sq.lift_snd _ _ _)
  let v : W ⟶ pullback (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s))
      (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s)) :=
    pullback.lift (pullback.fst _ _ ≫ map (𝟙 _) g hb') (pullback.snd _ _ ≫ map (𝟙 _) h hc') (by
      rw [Category.assoc, Category.assoc, map_π, map_π, pullback.condition])
  have hv : (monomorphisms SSet.{u}).rlp v :=
    rlp_of_isPullback (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (rlp_map_of_leftFibration g _ hb') (rlp_map_of_leftFibration h _ hc') (map_π _ _ _)
      (map_π _ _ _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  simp only [isColimit_iff]
  exact (exists_isInitialVertex_iff_of_rlp (rlp_map_horn₂₀_of_leftFibration q s hs)).1
    ((exists_isInitialVertex_iff_of_rlp (rlp_lift_map_horn₂₀ hs₀)).2
      ((exists_isInitialVertex_iff_of_rlp hv).1 ((exists_isInitialVertex_iff_of_rlp hu).2 hT)))

end Pushout

end coslice

end SSet

end
