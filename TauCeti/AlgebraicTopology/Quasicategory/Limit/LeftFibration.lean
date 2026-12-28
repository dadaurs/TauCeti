/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Coproduct
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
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
* `SSet.coslice.isColimitCocone_sigma_of_leftFibration` and
  `SSet.coslice.isColimitCocone_horn₂₀_of_leftFibration`: given cocones are colimit cocones.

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

@[reassoc]
private lemma homEquiv_symm_comp_π {K X C : SSet.{u}} {p : K ⟶ C}
    (τ : {τ : join K X ⟶ C // join.inl K X ≫ τ = p}) :
    homEquiv.symm τ ≫ π p = join.inr K X ≫ τ.val := by
  rw [comp_π, Equiv.apply_symm_apply]

private lemma isColimitCocone_of_isInitialVertex {K C : SSet.{u}} {φ : join K Δ[0] ⟶ C}
    (h : (coslice (join.inl K Δ[0] ≫ φ)).IsInitialVertex
      (yonedaEquiv (homEquiv.symm ⟨φ, rfl⟩))) : IsColimitCocone φ := by
  have := (isColimitCocone_iff _).2 ((isColimit_iff _).2 h)
  rwa [objEquiv_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at this

section Coproduct

variable {I : Type u} {F : I → SSet.{u}} (q : ∀ i, F i ⟶ S) [∀ i, LeftFibration (q i)]

/-- **Coproduct cocones from left fibrations.** Let `q i : F i ⟶ S` be left fibrations and let
`β i : Δ[0] ⋆ Δ[0] ⟶ F i` be edges whose sources are initial and whose targets form an initial
vertex `t` of the fibre product of the `F i` over `S`. Then the images of the `β i` in `S` form a
colimit cocone. -/
theorem isColimitCocone_sigma_of_leftFibration {β : ∀ i, join Δ[0] Δ[0] ⟶ F i}
    (hβ : ∀ i, (F i).IsInitialVertex (yonedaEquiv (join.inl _ _ ≫ β i)))
    {t : Δ[0] ⟶ widePullback S F q} (ht : (widePullback S F q).IsInitialVertex (yonedaEquiv t))
    (ht' : ∀ i, t ≫ WidePullback.π q i = join.inr _ _ ≫ β i)
    {r : join (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) Δ[0] ⟶ S}
    (hr : ∀ i, join.map (Sigma.ι _ i) (𝟙 _) ≫ r = β i ≫ q i)
    (hr' : join.inr _ _ ≫ r = t ≫ WidePullback.base q) : IsColimitCocone r := by
  let x' (i : I) : Δ[0] ⟶ F i := join.inl _ _ ≫ β i
  let p := join.inl _ _ ≫ r
  have hx' (i : I) : 𝟙 Δ[0] ≫ x' i ≫ q i = Sigma.ι _ i ≫ p := by
    rw [Category.id_comp, Category.assoc, ← hr, join.inl_map_assoc]
  -- The fibre product over `S` of the coslices under the initial vertices.
  let W := widePullback S (fun i ↦ coslice (x' i)) fun i ↦ π (x' i) ≫ q i
  let u : W ⟶ widePullback S F q :=
    WidePullback.lift (WidePullback.base _) (fun i ↦ WidePullback.π _ i ≫ π (x' i)) fun i ↦ by
      rw [Category.assoc, WidePullback.π_arrow]
  have hu : (monomorphisms SSet.{u}).rlp u := by
    intro M N j hj
    refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
    have (i : I) : HasLiftingProperty j (π (x' i)) := by
      have := (isInitialVertex_iff_rlp_monomorphisms_π _).1 (hβ i) j hj
      rwa [Equiv.symm_apply_apply] at this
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
  -- The edges `β i` form a vertex that maps to `t` and to the cocone `r`.
  let y : Δ[0] ⟶ W := WidePullback.lift (t ≫ WidePullback.base q)
    (fun i ↦ homEquiv.symm ⟨β i, rfl⟩) fun i ↦ by
      rw [homEquiv_symm_comp_π_assoc, ← reassoc_of% ht' i, WidePullback.π_arrow]
  have hyu : y ≫ u = t := by
    apply WidePullback.hom_ext
    · intro i
      rw [Category.assoc, WidePullback.lift_π, WidePullback.lift_π_assoc,
        homEquiv_symm_comp_π, ht']
    · rw [Category.assoc, WidePullback.lift_base, WidePullback.lift_base]
  have hyv : y ≫ v = homEquiv.symm ⟨r, rfl⟩ := by
    apply sigma_hom_ext
    · rw [Category.assoc, hv, WidePullback.lift_base, homEquiv_symm_comp_π, hr']
    · intro i
      refine hom_ext ?_
      rw [Category.assoc, hv', WidePullback.lift_π_assoc, homEquiv_comp_map_id_coe,
        Equiv.apply_symm_apply]
      refine .trans ?_ (homEquiv_comp_sigmaRestrict_coe p i _).symm
      rw [Equiv.apply_symm_apply, hr]
  rw [← hyu, yonedaEquiv_comp, isInitialVertex_app_iff_of_rlp_monomorphisms hu,
    ← isInitialVertex_app_iff_of_rlp_monomorphisms hv₀, ← yonedaEquiv_comp, hyv] at ht
  exact isColimitCocone_of_isInitialVertex ht

/-- **Coproducts from left fibrations.** Let `q i : F i ⟶ S` be left fibrations with initial
vertices `x i`. If the fibre product of the `F i` over `S` has an initial vertex, then the diagram
of the vertices `q i (x i)` has a colimit. -/
theorem exists_isColimit_sigma_of_leftFibration {x : ∀ i, F i _⦋0⦌}
    (hx : ∀ i, (F i).IsInitialVertex (x i))
    (hT : ∃ t, (widePullback S F q).IsInitialVertex t)
    {p : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ S}
    (hp : ∀ i, Sigma.ι _ i ≫ p = yonedaEquiv.symm ((q i).app _ (x i))) :
    ∃ c, IsColimit p c := by
  obtain ⟨t, ht⟩ := hT
  have h (i : I) := (isInitialVertex_iff_rlp_monomorphisms_π _).1 (hx i)
  choose b hb using fun i ↦ exists_app_eq_of_rlp (h i) ((WidePullback.π q i).app _ t)
  let β (i : I) := (homEquiv (yonedaEquiv.symm (b i))).val
  have hβ (i : I) : join.inl _ _ ≫ β i = yonedaEquiv.symm (x i) := (homEquiv _).property
  have hβ' (i : I) : yonedaEquiv.symm t ≫ WidePullback.π q i = join.inr _ _ ≫ β i := by
    rw [← comp_π, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hb]
  obtain ⟨F, hF, hF'⟩ := exists_sigma_hom (p := p) (yonedaEquiv.symm t ≫ WidePullback.base q)
    (fun i ↦ homEquiv.symm ⟨β i ≫ q i, by
      rw [reassoc_of% hβ i, hp, yonedaEquiv_symm_comp]⟩) fun i ↦ by
        rw [homEquiv_symm_comp_π, ← reassoc_of% hβ' i, WidePullback.π_arrow]
  refine ⟨yonedaEquiv F, (isColimitCocone_iff _).1 (isColimitCocone_sigma_of_leftFibration q
    (β := β) (t := yonedaEquiv.symm t) (fun i ↦ ?_) ?_ hβ' (fun i ↦ ?_) ?_)⟩
  · rw [hβ, Equiv.apply_symm_apply]
    exact hx i
  · rwa [Equiv.apply_symm_apply]
  · rw [objEquiv_apply, Equiv.symm_apply_apply, ← homEquiv_comp_sigmaRestrict_coe, hF',
      Equiv.apply_symm_apply]
  · rw [objEquiv_apply, Equiv.symm_apply_apply, ← comp_π, hF]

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

/-- **Pushout cocones from left fibrations.** Let `q : F ⟶ S`, `g : G ⟶ F` and `h : H ⟶ F` be left
fibrations, and let `σ : Λ[2, 0] ⋆ Δ[0] ⟶ F` be a cocone under a span whose source is initial. Let
`β` and `γ` be edges of `G` and `H` with initial sources which lift the edges of `σ` to the cone
point. If their targets form an initial vertex of the fibre product of `G` and `H` over `F`, then
the image of `σ` in `S` is a colimit cocone. -/
theorem isColimitCocone_horn₂₀_of_leftFibration (q : F ⟶ S) [LeftFibration q] (g : G ⟶ F)
    [LeftFibration g] (h : H ⟶ F) [LeftFibration h] {t₁ : T ⟶ G} {t₂ : T ⟶ H}
    (sq : IsPullback t₁ t₂ g h) {σ : join (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ F}
    (hσ : F.IsInitialVertex
      (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ join.inl _ _ ≫ σ)))
    {β : join Δ[0] Δ[0] ⟶ G} (hβ : G.IsInitialVertex (yonedaEquiv (join.inl _ _ ≫ β)))
    (hβ' : β ≫ g = join.map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 _) ≫ σ)
    {γ : join Δ[0] Δ[0] ⟶ H} (hγ : H.IsInitialVertex (yonedaEquiv (join.inl _ _ ≫ γ)))
    (hγ' : γ ≫ h = join.map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) (𝟙 _) ≫ σ)
    {t : Δ[0] ⟶ T} (ht : T.IsInitialVertex (yonedaEquiv t)) (ht₁ : t ≫ t₁ = join.inr _ _ ≫ β)
    (ht₂ : t ≫ t₂ = join.inr _ _ ≫ γ) : IsColimitCocone (σ ≫ q) := by
  have : Quasicategory F := quasicategory_of_innerFibration q
  let s := join.inl _ _ ≫ σ
  let b := join.inl _ _ ≫ β
  let c := join.inl _ _ ≫ γ
  have hb' : 𝟙 Δ[0] ≫ b ≫ g = stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s := by
    rw [Category.id_comp, Category.assoc, hβ', join.inl_map_assoc, Category.assoc]
  have hc' : 𝟙 Δ[0] ≫ c ≫ h = stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s := by
    rw [Category.id_comp, Category.assoc, hγ', join.inl_map_assoc, Category.assoc]
  have hπ {X : SSet.{u}} {x : Δ[0] ⟶ X} (hx : X.IsInitialVertex (yonedaEquiv x)) :
      (monomorphisms SSet.{u}).rlp (π x) := by
    rwa [isInitialVertex_iff_rlp_monomorphisms_π, Equiv.symm_apply_apply] at hx
  -- The fibre product over `F` of the coslices under `b` and `c`.
  let W := pullback (π b ≫ g) (π c ≫ h)
  let u : W ⟶ T := sq.lift (pullback.fst _ _ ≫ π _) (pullback.snd _ _ ≫ π _) (by
    rw [Category.assoc, Category.assoc, pullback.condition])
  have hu : (monomorphisms SSet.{u}).rlp u :=
    rlp_of_isPullback (IsPullback.of_hasPullback _ _) sq (hπ hβ) (hπ hγ) rfl rfl
      (sq.lift_fst _ _ _) (sq.lift_snd _ _ _)
  let v : W ⟶ pullback (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s))
      (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s)) :=
    pullback.lift (pullback.fst _ _ ≫ map (𝟙 _) g hb') (pullback.snd _ _ ≫ map (𝟙 _) h hc') (by
      rw [Category.assoc, Category.assoc, map_π, map_π, pullback.condition])
  have hv : (monomorphisms SSet.{u}).rlp v :=
    rlp_of_isPullback (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (rlp_map_of_leftFibration g _ hb') (rlp_map_of_leftFibration h _ hc') (map_π _ _ _)
      (map_π _ _ _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  -- The edges `β` and `γ` form a vertex that maps to `t` and to the restrictions of `σ`.
  let y : Δ[0] ⟶ W := pullback.lift (homEquiv.symm ⟨β, rfl⟩) (homEquiv.symm ⟨γ, rfl⟩) (by
    rw [homEquiv_symm_comp_π_assoc, homEquiv_symm_comp_π_assoc, ← reassoc_of% ht₁,
      ← reassoc_of% ht₂, sq.w])
  have hyu : y ≫ u = t := by
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, pullback.lift_fst_assoc, homEquiv_symm_comp_π, ht₁]
    · rw [Category.assoc, sq.lift_snd, pullback.lift_snd_assoc, homEquiv_symm_comp_π, ht₂]
  let z : Δ[0] ⟶ coslice s := homEquiv.symm ⟨σ, rfl⟩
  have hyz : y ≫ v = z ≫ pullback.lift
      (map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 F) (by simp))
      (map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) (𝟙 F) (by simp)) (by simp only [map_π]) := by
    apply pullback.hom_ext
    · refine hom_ext ?_
      rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, homEquiv_comp_map_id_coe, homEquiv_comp_map_coe,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, hβ', Category.comp_id]
    · refine hom_ext ?_
      rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        pullback.lift_snd_assoc, homEquiv_comp_map_id_coe, homEquiv_comp_map_coe,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, hγ', Category.comp_id]
  have hz : z ≫ map (𝟙 _) q (by rw [Category.id_comp, Category.assoc]) =
      homEquiv.symm ⟨σ ≫ q, rfl⟩ :=
    hom_ext (by rw [homEquiv_comp_map_id_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  rw [← hyu, yonedaEquiv_comp, isInitialVertex_app_iff_of_rlp_monomorphisms hu,
    ← isInitialVertex_app_iff_of_rlp_monomorphisms hv, ← yonedaEquiv_comp, hyz, yonedaEquiv_comp,
    isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_lift_map_horn₂₀ hσ),
    ← isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_map_horn₂₀_of_leftFibration q s
      (by rw [Category.id_comp, Category.assoc])), ← yonedaEquiv_comp, hz] at ht
  exact isColimitCocone_of_isInitialVertex ht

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
  have hs : s ≫ q = p := by
    apply horn₂₀.isPushout.hom_ext
    · rw [reassoc_of% hs₁, hp₁, yonedaEquiv_symm_comp]
    · rw [reassoc_of% hs₂, hp₂, yonedaEquiv_symm_comp]
  have hs₀ : F.IsInitialVertex (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s)) := by
    rwa [hs₁, stdSimplex.δ_comp_yonedaEquiv_symm, e₁.src_eq, Equiv.apply_symm_apply]
  have hb' : yonedaEquiv.symm b ≫ g = stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s := by
    rw [hs₁, stdSimplex.δ_comp_yonedaEquiv_symm, e₁.tgt_eq, yonedaEquiv_symm_comp]
  have hc' : yonedaEquiv.symm c ≫ h = stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s := by
    rw [hs₂, stdSimplex.δ_comp_yonedaEquiv_symm, e₂.tgt_eq, yonedaEquiv_symm_comp]
  -- Its cocones correspond to pairs of edges of `G` and `H` starting at `b` and `c`.
  obtain ⟨t, ht⟩ := hT
  obtain ⟨β, hβ⟩ := exists_app_eq_of_rlp ((isInitialVertex_iff_rlp_monomorphisms_π b).1 hb)
    (t₁.app _ t)
  obtain ⟨γ, hγ⟩ := exists_app_eq_of_rlp ((isInitialVertex_iff_rlp_monomorphisms_π c).1 hc)
    (t₂.app _ t)
  let β' : Δ[0] ⟶ coslice (yonedaEquiv.symm b) := yonedaEquiv.symm β
  let γ' : Δ[0] ⟶ coslice (yonedaEquiv.symm c) := yonedaEquiv.symm γ
  have hβ' : yonedaEquiv.symm t ≫ t₁ = β' ≫ π _ := by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hβ]
  have hγ' : yonedaEquiv.symm t ≫ t₂ = γ' ≫ π _ := by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hγ]
  let w : Δ[0] ⟶ pullback (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s))
      (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s)) :=
    pullback.lift (β' ≫ map (𝟙 _) g (by rw [Category.id_comp, hb']))
      (γ' ≫ map (𝟙 _) h (by rw [Category.id_comp, hc'])) (by
        rw [Category.assoc, Category.assoc, map_π, map_π, ← reassoc_of% hβ', ← reassoc_of% hγ',
          sq.w])
  obtain ⟨z, hz⟩ := exists_app_eq_of_rlp (rlp_lift_map_horn₂₀ hs₀) (yonedaEquiv w)
  let z' : Δ[0] ⟶ coslice s := yonedaEquiv.symm z
  have hz' : z' ≫ pullback.lift (map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 F) (by simp))
      (map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) (𝟙 F) (by simp)) (by simp only [map_π]) = w := by
    rw [yonedaEquiv_symm_comp, hz, Equiv.symm_apply_apply]
  have hz₁ := congrArg (fun k ↦ (homEquiv (k ≫ pullback.fst _ _)).val) hz'
  have hz₂ := congrArg (fun k ↦ (homEquiv (k ≫ pullback.snd _ _)).val) hz'
  simp only [Category.assoc, w, pullback.lift_fst, pullback.lift_snd, homEquiv_comp_map_coe,
    join.map_id, Category.id_comp, Category.comp_id] at hz₁ hz₂
  refine ⟨_, (isColimitCocone_iff_of_eq (φ := (homEquiv z').val ≫ q) (by
    rw [reassoc_of% (homEquiv z').property, hs])).1 (isColimitCocone_horn₂₀_of_leftFibration q g h
      sq (β := (homEquiv β').val) (γ := (homEquiv γ').val) (t := yonedaEquiv.symm t) ?_ ?_
        hz₁.symm ?_ hz₂.symm ?_ (by rw [hβ', comp_π]) (by rw [hγ', comp_π]))⟩
  · rwa [(homEquiv z').property]
  · rwa [(homEquiv β').property, Equiv.apply_symm_apply]
  · rwa [(homEquiv γ').property, Equiv.apply_symm_apply]
  · rwa [Equiv.apply_symm_apply]

end Pushout

end coslice

end SSet

end
