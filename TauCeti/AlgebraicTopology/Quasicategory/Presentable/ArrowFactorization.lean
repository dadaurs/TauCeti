/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ArrowLift
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FilteredPresentation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategoryPointwise
import TauCeti.AlgebraicTopology.Quasicategory.VertexReplacement
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.InfiniteSpine

/-!
# Factoring maps to a coCartesian arrow through compact coCartesian arrows
-/

public section

universe w u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial

namespace SSet

open coCartesianArrows

variable {κ : Cardinal.{w}}

section

variable {X S E : SSet.{u}} (p : X ⟶ S) {s t : S _⦋0⦌} (e : Edge s t) (g : X ⟶ E)

variable (κ) in
/-- The arrows of `E` over `g A` which are equivalent to the image of a coCartesian arrow over `A`
with `κ`-compact source. -/
@[expose]
def coCartesianArrows.IsCompactOver (A : (coCartesianArrows p e : SSet) _⦋0⦌)
    (v : (slice (const ((toArrow p e g).app _ A) : Δ[0] ⟶ (ihom Δ[1]).obj E)) _⦋0⦌) : Prop :=
  ∃ w : (slice (const A : Δ[0] ⟶ coCartesianArrows p e)) _⦋0⦌,
    IsCardinalCompact ((source p e).app _ ((slice.π _).app _ w)) κ ∧
      ∃ a : Edge ((toArrowOver p e g A).app _ w) v, a.IsEquivalence

variable {p e g} [CoCartesianFibration p] [S.IsStrictSegal] [S.Quasicategory] [E.Quasicategory]

omit [CoCartesianFibration p] [S.IsStrictSegal] [S.Quasicategory] [E.Quasicategory] in
/-- A cocone in a slice is a colimit cocone if its image in the quasicategory is. -/
private lemma isColimitCocone_of_comp_slice_π {C K L : SSet.{u}} {r : L ⟶ C}
    {φ : join K Δ[0] ⟶ slice r} (h : IsColimitCocone (φ ≫ slice.π r)) : IsColimitCocone φ := by
  refine (isColimitCocone_iff_of_eq rfl).2 (slice.isColimit_of_isColimit_map _ ?_)
  rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply]

omit [S.IsStrictSegal] [E.Quasicategory] in
/-- Lifts of colimit cocones of sources with prescribed apex. -/
private lemma exists_lift_source {A : (coCartesianArrows p e : SSet) _⦋0⦌} {K : SSet.{u}}
    {φ : join K Δ[0] ⟶ (fiber p s : SSet)}
    (hφ : join.inr _ _ ≫ φ = const ((source p e).app _ A)) :
    ∃ ψ : join K Δ[0] ⟶ (coCartesianArrows p e : SSet), ψ ≫ source p e = φ ∧
      join.inr _ _ ≫ ψ = const A := by
  have := rlp_source p e (join.inr K Δ[0]) inferInstance
  have sq : CommSq (const A) (join.inr K Δ[0]) (source p e) φ := ⟨by rw [hφ, const_comp]⟩
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

end

variable {X S E : SSet.{w + 1}} {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t} {g : X ⟶ E}
  [CoCartesianFibration p] [S.IsStrictSegal] [S.Quasicategory] [E.Quasicategory]

omit [S.IsStrictSegal] [S.Quasicategory] in
/-- The image in `E` of a coCartesian arrow with `κ`-compact source is a `κ`-compact arrow. -/
theorem IsStrictCompactEmbedding.isCardinalCompact_toArrow (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    [HasColimitsOfSize.{w, w + 1} E] [IsCardinalAccessible E κ]
    {A : (coCartesianArrows p e : SSet) _⦋0⦌} (hA : IsCardinalCompact ((source p e).app _ A) κ) :
    IsCardinalCompact ((toArrow p e g).app _ A) κ := by
  have hB {s : S _⦋0⦌} (z : (fiber p s : SSet) _⦋0⦌) (hz : IsCardinalCompact z κ) :
      IsCardinalCompact (((fiber p s).ι ≫ g).app _ z) κ :=
    hg.isCardinalCompact_app _ ⟨s, z, rfl, hz⟩
  refine (isCardinalCompact_ihom_iff hκ hκ' (hasCardinalLT_of_finite _ κ hκ.aleph0_le) _).2
    fun i ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  rw [← NatTrans.comp_app_apply]
  fin_cases i
  · change IsCardinalCompact ((_ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) E).app _ A) κ
    rw [toArrow_evalAt_zero]
    exact hB _ hA
  · change IsCardinalCompact ((_ ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) E).app _ A) κ
    rw [toArrow_evalAt_one]
    obtain ⟨T⟩ := CoCartesianFibration.exists_transport p e
    obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1 (equivalentFunctors_target p e T)
    have h := (ha.map (evalAt A _)).isCardinalCompact_iff (κ := κ)
    simp only [evalAt_app_ihomObj₀Equiv_symm] at h
    exact hB _ (h.1 (hp.isCardinalCompact_app T _ hA))

omit [S.IsStrictSegal] in
/-- Every map from a `κ`-compact arrow of `E` to a coCartesian arrow factors through a coCartesian
arrow with `κ`-compact source. -/
theorem IsStrictCompactEmbedding.exists_isCompactOver (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    [HasColimitsOfSize.{w, w + 1} E] [IsCardinalAccessible E κ]
    (A : (coCartesianArrows p e : SSet) _⦋0⦌)
    (v : (slice (const ((toArrow p e g).app _ A) : Δ[0] ⟶ (ihom Δ[1]).obj E)) _⦋0⦌)
    (hv : IsCardinalCompact ((slice.π _).app _ v) κ) :
    ∃ q, Nonempty (Edge v q) ∧ IsCompactOver κ p e g A q ∧
      IsCardinalCompact ((slice.π _).app _ q) κ := by
  have := hp.isCardinalAccessible s
  have := hp.hasCardinalSmallColimits s
  obtain ⟨K, _, _, _, q, a, hq, ha, hx⟩ :=
    IsCardinalAccessible.exists_isColimit_quasicategory.{w, w + 1} κ ((source p e).app _ A)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_lift_source (A := A) (φ := (coslice.objEquiv a).val) (by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_const, ← hx, coslice.π_app])
  have hc := (hg.isColimitCocone_comp_toArrow hp hκ (φ := ψ) (by
    rw [hψ, isColimitCocone_iff]; exact ha))
  let Q : K ⟶ slice (const A : Δ[0] ⟶ coCartesianArrows p e) := slice.homEquiv.symm ⟨ψ, hψ'⟩
  have hQ : Q ≫ toArrowOver p e g A = slice.homEquiv.symm ⟨ψ ≫ toArrow p e g, by
      rw [reassoc_of% hψ', const_comp]⟩ := by
    apply slice.homEquiv.injective
    apply Subtype.ext
    rw [homEquiv_comp_toArrowOver_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hK (k : K _⦋0⦌) :
      IsCardinalCompact ((source p e).app _ ((slice.π _).app _ (Q.app _ k))) κ := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Category.assoc, slice.comp_π,
      Equiv.apply_symm_apply, Category.assoc, hψ, (coslice.objEquiv a).property]
    exact hq k
  obtain ⟨k, ⟨f⟩⟩ := comma.nonempty_iff.1
    (isWeaklyContractible_comma_homEquiv_symm (κ := κ) ((isColimitCocone_iff_of_eq rfl).1 hc)
      (x := (toArrow p e g).app _ A) (by
        rw [Equiv.apply_symm_apply, reassoc_of% hψ', const_comp]) v).nonempty
  simp only [Equiv.apply_symm_apply, ← hQ] at f
  refine ⟨_, ⟨f⟩, ⟨Q.app _ k, hK k, Edge.id _, Edge.isEquivalence_id _⟩, ?_⟩
  have h := hg.isCardinalCompact_toArrow hp hκ hκ' (hK k)
  rwa [← NatTrans.comp_app_apply, Category.assoc, toArrowOver_π]

/-- The arrows equivalent to coCartesian arrows with `κ`-compact source are closed under colimits of
sequences. -/
theorem IsStrictCompactEmbedding.isCompactOver_of_isColimit (hg : IsStrictCompactEmbedding κ p g)
    (hp : HasAccessibleFibers κ p) (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (A : (coCartesianArrows p e : SSet) _⦋0⦌)
    (q : infiniteSpine ⟶ slice (const ((toArrow p e g).app _ A) : Δ[0] ⟶ (ihom Δ[1]).obj E))
    (hq : ∀ k, IsCompactOver κ p e g A (q.app _ k)) (a : (coslice q) _⦋0⦌)
    (ha : coslice.IsColimit q a) : IsCompactOver κ p e g A ((coslice.π q).app _ a) := by
  choose w hw b hb using hq
  obtain ⟨q', hq', hqq'⟩ := exists_equivalentFunctors_of_vertices q _ b hb
  obtain ⟨m, rfl, hm⟩ := hg.exists_lift_toArrowOver q' w hq'
  have := hp.hasCardinalSmallColimits s
  obtain ⟨c, hc⟩ := HasCardinalSmallColimits.exists_isColimit κ
    (infiniteSpine.hasCardinalLT_N hκ') (m ≫ slice.π _ ≫ source p e)
  -- The colimit cocone of the sources, lifted to coCartesian arrows over `A`.
  have := rlp_source p e (join.inl infiniteSpine Δ[0]) inferInstance
  have sq : CommSq (m ≫ slice.π _) (join.inl infiniteSpine Δ[0]) (source p e)
    (coslice.objEquiv c).val := ⟨by rw [(coslice.objEquiv c).property, Category.assoc]⟩
  have hφ : IsColimitCocone (sq.lift ≫ source p e) := by
    rw [sq.fac_right, isColimitCocone_iff]
    exact hc
  have hψ : IsColimitCocone sq.lift := by
    refine (isColimitCocone_iff_of_eq rfl).2
      ((coslice.isColimit_map_iff_of_rlp (rlp_source p e) (Category.id_comp _) _).1 ?_)
    rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply]
  obtain ⟨c', -, hcc'⟩ := slice.exists_isColimit m _
    ((isColimitCocone_iff_of_eq sq.fac_left).1 hψ)
  let φ := (coslice.objEquiv c').val
  have hφπ : φ ≫ slice.π _ = sq.lift := by
    have h := congrArg (fun x ↦ (coslice.objEquiv x).val) hcc'
    rwa [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, Equiv.apply_symm_apply] at h
  have hw' (k) : IsCardinalCompact ((join.inl _ _ ≫ sq.lift ≫ source p e).app _ k) κ := by
    rw [sq.fac_left_assoc, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hm]
    exact hw k
  have h₁ : IsColimitCocone (φ ≫ toArrowOver p e g A) := isColimitCocone_of_comp_slice_π (by
    rw [Category.assoc, toArrowOver_π, reassoc_of% hφπ]
    exact hg.isColimitCocone_comp_toArrow_of_infiniteSpine hp hφ hw')
  obtain ⟨b, hb⟩ := EquivalentFunctors.iff_exists_edge.1 hqq'
  obtain ⟨d, hd⟩ := h₁.exists_isEquivalence ((isColimitCocone_iff a).2 ha)
    (a := b.ofEq (by rw [← Category.assoc, (coslice.objEquiv c').property])
      (by rw [(coslice.objEquiv a).property])) ((Edge.isEquivalence_ofEq_iff _ _).2 hb)
  let z : (join infiniteSpine Δ[0]) _⦋0⦌ := yonedaEquiv (join.inr _ _)
  have := hp.isCardinalAccessible s
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := (fiber p s : SSet)) (κ := κ)
  refine ⟨φ.app _ z, ?_, (d.map (evalAt z _)).ofEq ?_ ?_,
    (Edge.isEquivalence_ofEq_iff _ _).2 (hd.map _)⟩
  · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, reassoc_of% hφπ]
    exact hφ.isCardinalCompact_app hκ (infiniteSpine.hasCardinalLT_N hκ') hw' z
  · rw [evalAt_app_ihomObj₀Equiv_symm, NatTrans.comp_app_apply]
  · rw [evalAt_app_ihomObj₀Equiv_symm, coslice.π_app, yonedaEquiv_comp]

end SSet
