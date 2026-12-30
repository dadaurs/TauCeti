/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Relative
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ColimitEdges
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckResolution

/-!
# CoCartesian lifts from a relative monadic adjunction

Let `p : C ⟶ S` and `q : D ⟶ S` be categorical fibrations, and let `F : C ⟶ D` be left adjoint to
`G : D ⟶ C` relative to `S`. Suppose that `q` has fibrewise realizations, that `G` preserves
them and that `G` is conservative. Then the adjunctions between the fibres satisfy the Barr–Beck
condition. Hence every object of a fibre of `q` is a realization of objects in the image of `F`, and
`q` is a coCartesian fibration as soon as edges of `S` have coCartesian lifts at these objects.

## Main results

* `SSet.RelativeAdjunction.isBarrBeck_pullback`: the adjunctions between the fibres satisfy the
  Barr–Beck condition.
* `SSet.RelativeAdjunction.exists_isColimitCocone_resolution`: resolutions by free objects.
* `SSet.RelativeAdjunction.coCartesianFibration`: the criterion for `q` to be a coCartesian
  fibration.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.7.3.5 and Proposition 4.7.3.14, for the resolutions.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

/-- Whether an edge is an equivalence depends only on the underlying `1`-simplex. -/
lemma Edge.IsEquivalence.of_edge_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (he : e.IsEquivalence) (h : e.edge = e'.edge) : e'.IsEquivalence := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, h]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  obtain rfl : e = e' := Edge.ext h
  exact he

/-- CoCartesian lifts can be transported along an equivalence in a fibre. -/
lemma Edge.IsCoCartesian.exists_of_isEquivalence {X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S}
    [InnerFibration p] {x x' y : X _⦋0⦌} {f : Edge x y} (hf : f.IsCoCartesian p) (a : Edge x x')
    (ha : a.IsEquivalence) (hap : p.app _ a.edge = S.σ 0 (p.app _ x)) :
    ∃ f' : Edge x' y, f'.IsCoCartesian p ∧ p.app _ f'.edge = p.app _ f.edge := by
  have := quasicategory_of_innerFibration p
  have hx : S.δ 1 (p.app _ f.edge) = p.app _ x :=
    (δ_naturality_apply p 1 f.edge).symm.trans (congrArg (p.app _) f.src_eq)
  -- An inverse of `a` in the fibre.
  obtain ⟨b, c, hc⟩ := exists_compStruct_of_exists_lift_horn_zero p
    (S.σ 0 (S.σ 0 (p.app _ x))) a (.id x)
    ((ConcreteCategory.congr_hom (S.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)) _).trans
      ((congrArg (S.σ 0) (δ_comp_σ_succ_apply (0 : Fin 1) _)).trans hap.symm))
    ((δ_comp_σ_succ_apply (0 : Fin 2) _).trans (σ_naturality_apply p 0 x).symm)
    fun σ₀ hσ₀ hτ ↦ (ha.isCoCartesian p).exists_lift_horn_zero σ₀ hσ₀ _ hτ
  have hb : b.IsEquivalence := c.isEquivalence₁₂ ha (isEquivalence_id x)
  have hbp : p.app _ b.edge = S.σ 0 (p.app _ x) := by
    rw [← c.d₀, δ_naturality_apply, hc]
    exact δ_comp_σ_self_apply (0 : Fin 2) _
  obtain ⟨f', c', hc'⟩ := InnerFibration.exists_compStruct p (S.σ 0 (p.app _ f.edge)) b f
    ((ConcreteCategory.congr_hom (S.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)) _).trans
      ((congrArg (S.σ 0) hx).trans hbp.symm))
    (δ_comp_σ_self_apply (0 : Fin 2) _)
  refine ⟨f', (hb.isCoCartesian p).of_compStruct hf c', ?_⟩
  rw [← c'.d₁, δ_naturality_apply, hc']
  exact δ_comp_σ_succ_apply (0 : Fin 2) _

namespace RelativeAdjunction

variable {C D S : SSet.{u}} [S.Quasicategory] {p : C ⟶ S} {q : D ⟶ S}

section fiber

variable (s : S _⦋0⦌)

omit [S.Quasicategory] in
private lemma comp_fst_comp {K : SSet.{u}} (ψ : K ⟶ Limits.pullback q (const s : Δ[0] ⟶ S)) :
    (ψ ≫ Limits.pullback.fst _ _) ≫ q = const s := by
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, comp_const]

omit [S.Quasicategory] in
private lemma map_fst_app (y : (Limits.pullback q (const s : Δ[0] ⟶ S)) _⦋0⦌) :
    q.app _ ((Limits.pullback.fst q (const s : Δ[0] ⟶ S)).app _ y) = s := by
  have h := congrArg yonedaEquiv (comp_fst_comp s (yonedaEquiv.symm y))
  rwa [yonedaEquiv_const, yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h

omit [S.Quasicategory] in
private lemma map_map_fst_edge {y z : (Limits.pullback q (const s : Δ[0] ⟶ S)) _⦋0⦌}
    (a : Edge y z) : q.app _ (a.map (Limits.pullback.fst _ _)).edge = S.σ 0 s := by
  rw [Edge.map_edge, ← NatTrans.comp_app_apply, Limits.pullback.condition, NatTrans.comp_app_apply,
    const_app_one]
  rfl

omit [S.Quasicategory] in
private lemma innerFibration_snd [InnerFibration q] :
    InnerFibration (Limits.pullback.snd q (const s : Δ[0] ⟶ S)) :=
  .of_isPullback (IsPullback.of_hasPullback _ _)

variable [InnerFibration q]

private lemma isEquivalence_of_map_fst {x y : (Limits.pullback q (const s : Δ[0] ⟶ S)) _⦋0⦌}
    (e : Edge x y) (he : (e.map (Limits.pullback.fst _ _)).IsEquivalence) : e.IsEquivalence := by
  have := innerFibration_snd (q := q) s
  rw [Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _
    (Limits.pullback.snd q (const s))]
  refine ⟨.of_isPullback (IsPullback.of_hasPullback q (const s)) (he.isCoCartesian q), ?_⟩
  exact (Edge.isEquivalence_id (yonedaEquiv (𝟙 Δ[0]))).of_edge_eq
    (yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The inclusion of a fibre creates realizations. -/
private lemma isColimitCocone_of_comp_fst
    {ψ : join simplicialShape.{u} Δ[0] ⟶ Limits.pullback q (const s : Δ[0] ⟶ S)}
    (h : IsColimitCocone (ψ ≫ Limits.pullback.fst _ _)) : IsColimitCocone ψ :=
  .of_isPullback (IsPullback.of_hasPullback q (const s)) h
    (by
      rw [stdSimplex.isTerminalObj₀.hom_ext (ψ ≫ Limits.pullback.snd _ _)
        (const (yonedaEquiv (𝟙 Δ[0])))]
      exact simplicialShape.isColimitCocone_const _)
    (by
      rw [← Category.assoc, comp_fst_comp]
      exact simplicialShape.isColimitCocone_const _)

private lemma exists_isColimitCocone_fiber (hq : HasFiberwiseRealizations q)
    (d : simplicialShape.{u} ⟶ Limits.pullback q (const s : Δ[0] ⟶ S)) :
    ∃ ψ : join simplicialShape.{u} Δ[0] ⟶ Limits.pullback q (const s : Δ[0] ⟶ S),
      join.inl _ _ ≫ ψ = d ∧ IsColimitCocone ψ ∧ IsColimitCocone (ψ ≫ Limits.pullback.fst _ _) := by
  obtain ⟨ψ, hd, hψ, hψq⟩ := hasFiberwiseColimits_iff.1 hq s (d ≫ Limits.pullback.fst _ _)
    (comp_fst_comp s d)
  have h : Limits.pullback.lift ψ (stdSimplex.isTerminalObj₀.from _) (by rw [hψq, comp_const]) ≫
      Limits.pullback.fst q (const s : Δ[0] ⟶ S) = ψ := Limits.pullback.lift_fst _ _ _
  refine ⟨Limits.pullback.lift ψ (stdSimplex.isTerminalObj₀.from _) (by rw [hψq, comp_const]), ?_,
    isColimitCocone_of_comp_fst s (by rwa [h]), by rwa [h]⟩
  refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, h, hd]

private lemma isColimitCocone_comp_fst [D.Quasicategory] (hq : HasFiberwiseRealizations q)
    {ψ : join simplicialShape.{u} Δ[0] ⟶ Limits.pullback q (const s : Δ[0] ⟶ S)}
    (hψ : IsColimitCocone ψ) : IsColimitCocone (ψ ≫ Limits.pullback.fst _ _) := by
  have := innerFibration_snd (q := q) s
  have : (Limits.pullback q (const s : Δ[0] ⟶ S)).Quasicategory :=
    quasicategory_of_innerFibration (Limits.pullback.snd _ _)
  obtain ⟨ψ', h, hψ', h'⟩ := exists_isColimitCocone_fiber s hq (join.inl _ _ ≫ ψ)
  exact hψ'.comp_of_comp hψ h h'

end fiber

variable [D.Quasicategory] [InnerFibration p] (A : RelativeAdjunction p q)

/-- **The Barr–Beck condition on fibres.** If `q` has fibrewise realizations, preserved by the right
adjoint, and the right adjoint is conservative, then the right adjoints between the fibres satisfy
the Barr–Beck condition. -/
theorem isBarrBeck_pullback [InnerFibration q] (hq : HasFiberwiseRealizations q)
    (hc : ∀ ⦃x y : D _⦋0⦌⦄ (e : Edge x y), (e.map A.right).IsEquivalence → e.IsEquivalence)
    (hG : ∀ (s : S _⦋0⦌) (ψ : join simplicialShape.{u} Δ[0] ⟶ D), ψ ≫ q = const s →
      IsColimitCocone ψ → IsColimitCocone (ψ ≫ A.right)) (s : S _⦋0⦌) :
    IsBarrBeck (A.pullback (const s : Δ[0] ⟶ S)).right where
  isEquivalence_of_map x y e he := by
    refine isEquivalence_of_map_fst s e (hc _ ?_)
    have h := he.map (Limits.pullback.fst p (const s : Δ[0] ⟶ S))
    refine h.of_edge_eq ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (A.pullback_right_fst _) _) e.edge
  exists_isColimitCocone d _ := by
    obtain ⟨ψ, h, hψ, -⟩ := exists_isColimitCocone_fiber s hq d
    exact ⟨ψ, h, hψ⟩
  isColimitCocone_comp φ _ hφ := by
    refine isColimitCocone_of_comp_fst s ?_
    rw [Category.assoc, pullback_right_fst, ← Category.assoc]
    exact hG s _ (comp_fst_comp s φ) (isColimitCocone_comp_fst s hq hφ)

/-- **Resolutions by free objects.** Let `F ⊣ G` be an adjunction relative to `S` such that
`q : D ⟶ S` has fibrewise realizations, preserved by the conservative functor `G`. Then every
object of `D` is the realization, in its fibre, of a simplicial object whose terms are in the image
of `F`. -/
theorem exists_isColimitCocone_resolution [InnerFibration q]
    (h : ∀ c, IsIso (A.zigzag c)) (hq : HasFiberwiseRealizations q)
    (hc : ∀ ⦃x y : D _⦋0⦌⦄ (e : Edge x y), (e.map A.right).IsEquivalence → e.IsEquivalence)
    (hG : ∀ (s : S _⦋0⦌) (ψ : join simplicialShape.{u} Δ[0] ⟶ D), ψ ≫ q = const s →
      IsColimitCocone ψ → IsColimitCocone (ψ ≫ A.right)) (x : D _⦋0⦌) :
    ∃ φ : join simplicialShape.{u} Δ[0] ⟶ D, IsColimitCocone φ ∧ φ ≫ q = const (q.app _ x) ∧
      (∃ a : Edge (yonedaEquiv (join.inr _ _ ≫ φ)) x, a.IsEquivalence ∧
        q.app _ a.edge = S.σ 0 (q.app _ x)) ∧
      ∀ k : simplicialShape.{u} _⦋0⦌, ∃ (c : C _⦋0⦌)
        (i : Edge (A.left.app _ c) ((join.inl _ _ ≫ φ).app _ k)), i.IsEquivalence ∧
          q.app _ i.edge = S.σ 0 (q.app _ x) := by
  have := innerFibration_snd (q := p) (q.app _ x)
  have := innerFibration_snd (q := q) (q.app _ x)
  let b : Δ[0] ⟶ S := const (q.app _ x)
  have h₁ : (Limits.pullback p b).Quasicategory :=
    quasicategory_of_innerFibration (Limits.pullback.snd _ _)
  have h₂ : (Limits.pullback q b).Quasicategory :=
    quasicategory_of_innerFibration (Limits.pullback.snd _ _)
  let x' : (Limits.pullback q b) _⦋0⦌ :=
    yonedaEquiv (Limits.pullback.lift (const x) (𝟙 _) (by simp [b]))
  have hx' : (Limits.pullback.fst q b).app _ x' = x := by
    rw [← yonedaEquiv_comp, Limits.pullback.lift_fst, yonedaEquiv_const]
  obtain ⟨ψ, hψ, -, ⟨a, ha⟩, hk⟩ :=
    ((A.pullback b).adjunction fun c ↦ A.isIso_zigzag_pullback b h c)
      |>.exists_isColimitCocone_of_isBarrBeck (A.isBarrBeck_pullback hq hc hG _) x'
  have h₀ : (Limits.pullback.fst q b).app _ (yonedaEquiv (join.inr _ _ ≫ ψ)) =
      yonedaEquiv (join.inr _ _ ≫ ψ ≫ Limits.pullback.fst q b) := by
    rw [← Category.assoc, ← yonedaEquiv_comp]
  refine ⟨ψ ≫ Limits.pullback.fst q b, isColimitCocone_comp_fst _ hq hψ, comp_fst_comp _ ψ,
    ⟨(a.map (Limits.pullback.fst q b)).ofEq h₀ hx', (Edge.isEquivalence_ofEq_iff _ _).2 (ha.map _),
      (congrArg (q.app _) (Edge.ofEq_edge (a.map (Limits.pullback.fst q b)) h₀ hx')).trans
        (map_map_fst_edge _ a)⟩, fun k ↦ ?_⟩
  obtain ⟨c, i, hi⟩ : ∃ (c : (Limits.pullback p b) _⦋0⦌)
      (i : Edge ((A.pullback b).left.app _ c) ((join.inl _ _ ≫ ψ).app _ k)),
        i.IsEquivalence := (hk k).imp' _ fun _ h ↦ h
  have hz : (Limits.pullback.fst q b).app _ ((A.pullback b).left.app _ c) =
      A.left.app _ ((Limits.pullback.fst p b).app _ c) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (A.pullback_left_fst b) _) c
  exact ⟨_, (i.map (Limits.pullback.fst q b)).ofEq hz rfl,
    (Edge.isEquivalence_ofEq_iff _ _).2 (hi.map _),
      (congrArg _ (Edge.ofEq_edge _ _ _)).trans (map_map_fst_edge _ _)⟩

/-- **CoCartesian lifts from a relative monadic adjunction.** Let `F ⊣ G` be an adjunction relative
to `S` such that `q : D ⟶ S` has fibrewise realizations, preserved by the conservative functor `G`.
If the edges of `S` have coCartesian lifts at the objects in the image of `F`, then `q` is a
coCartesian fibration. -/
theorem coCartesianFibration [CategoricalFibration q]
    (h : ∀ c, IsIso (A.zigzag c)) (hq : HasFiberwiseRealizations q)
    (hc : ∀ ⦃x y : D _⦋0⦌⦄ (e : Edge x y), (e.map A.right).IsEquivalence → e.IsEquivalence)
    (hG : ∀ (s : S _⦋0⦌) (ψ : join simplicialShape.{u} Δ[0] ⟶ D), ψ ≫ q = const s →
      IsColimitCocone ψ → IsColimitCocone (ψ ≫ A.right))
    (hF : ∀ (c : C _⦋0⦌) ⦃t : S _⦋0⦌⦄ (e : Edge (q.app _ (A.left.app _ c)) t),
      ∃ (y : D _⦋0⦌) (f : Edge (A.left.app _ c) y), f.IsCoCartesian q ∧
        (f.map q).edge = e.edge) : CoCartesianFibration q where
  exists_isCoCartesian_lift {x t} e := by
    obtain ⟨φ, hφ, hφq, ⟨a, ha, haq⟩, hk⟩ := A.exists_isColimitCocone_resolution h hq hc hG x
    have hsrc {z z' : D _⦋0⦌} (i : Edge z z') (hi : q.app _ i.edge = S.σ 0 (q.app _ x)) :
        q.app _ z = q.app _ x := by
      rw [← i.src_eq, δ_naturality_apply, hi]
      exact δ_comp_σ_succ_apply (0 : Fin 1) _
    obtain ⟨y, f, hf, hfe⟩ := IsColimitCocone.exists_isCoCartesian_lift_simplicialShape (p := q) e
      hφ hφq (fun k ↦ by
        obtain ⟨c, i, hi, hiq⟩ := hk k
        obtain ⟨z, f, hf, hfe⟩ := hF c (t := t)
          (Edge.mk e.edge (e.src_eq.trans (hsrc i hiq).symm) e.tgt_eq)
        obtain ⟨f', hf', h'⟩ := hf.exists_of_isEquivalence i hi (by rw [hiq, hsrc i hiq])
        exact ⟨z, f', hf', h'.trans hfe⟩) (hasFiberwiseColimits_iff.1 hq t)
    obtain ⟨f', hf', h'⟩ := hf.exists_of_isEquivalence a ha (by rw [haq, hsrc a haq])
    exact ⟨y, f', hf', h'.trans hfe⟩

end RelativeAdjunction

end SSet
