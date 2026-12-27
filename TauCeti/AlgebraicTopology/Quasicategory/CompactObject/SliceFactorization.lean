/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Accessible
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FilteredFactorization
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.InfiniteSpine
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice

/-!
# Improving maps from compact objects

Let `E` be a `κ`-accessible quasicategory with `κ`-small colimits, for an uncountable regular
cardinal `κ`, let `x` be an object of `E`, and let `Θ r : E ⟶ X r` be fewer than `κ` functors which
preserve `κ`-filtered colimits, `κ`-small colimits and `κ`-compact objects. Let `Q r` be a class of
objects of `(X r)_{/Θ r x}` which is closed under colimits of sequences. If for every `κ`-compact
`c ⟶ x` the map `Θ r c ⟶ Θ r x` factors through a `κ`-compact object in `Q r`, then every
`κ`-compact `c ⟶ x` factors through a `κ`-compact `c' ⟶ x` such that `Θ r c' ⟶ Θ r x` is in `Q r`
for all `r` (`SSet.slice.exists_isCardinalCompact_forall`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.4.6.6.
-/

public section

universe w u

open CategoryTheory Limits Simplicial

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}}

/-- Fewer than `κ` edges out of a vertex form a `κ`-small diagram. -/
private lemma exists_star [Fact κ.IsRegular] {ι : Type u} (hι : HasCardinalLT ι κ) {Y : SSet.{u}}
    [Quasicategory Y] {c : Y _⦋0⦌} {d : ι → Y _⦋0⦌} (e : ∀ r, Edge c (d r)) :
    ∃ (K : SSet.{u}) (_ : HasCardinalLT K.N κ) (D : K ⟶ Y),
      (∀ k, D.app _ k = c ∨ ∃ r, D.app _ k = d r) ∧
      ∀ b : (coslice D) _⦋0⦌, ∃ (e' : Edge c ((coslice.π D).app _ b))
        (m : ∀ r, Edge (d r) ((coslice.π D).app _ b)), ∀ r,
        homMk (e r) ≫ homMk (m r) = homMk e' := by
  let L : SSet.{u} := ∐ fun _ : ι ↦ Δ[0]
  let f (r : ι) : join Δ[0] Δ[0] ⟶ Y := (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (e r).edge
  have hf (r : ι) : join.inl _ _ ≫ f r = const c := by
    have h := ((join.coneEdgeEquiv (d r) c).symm (e r)).property.1
    rwa [join.coneEdgeEquiv_symm_apply_coe] at h
  have hf' (r : ι) : join.inr _ _ ≫ f r = const (d r) := by
    have h := ((join.coneEdgeEquiv (d r) c).symm (e r)).property.2
    rwa [join.coneEdgeEquiv_symm_apply_coe] at h
  let F : L ⟶ coslice (const c : Δ[0] ⟶ Y) :=
    Sigma.desc fun r ↦ coslice.homEquiv.symm ⟨f r, hf r⟩
  let D : join Δ[0] L ⟶ Y := (coslice.homEquiv F).val
  have hD (r : ι) : join.map (𝟙 _) (Sigma.ι _ r) ≫ D = f r := by
    rw [← coslice.homEquiv_comp_coe, Sigma.ι_comp_desc, Equiv.apply_symm_apply]
  have hD₀ : join.inl _ _ ≫ D = const c := (coslice.homEquiv F).property
  have hL {n : ℕ} (y : L _⦋n⦌) :
      ∃ r x, (Sigma.ι (fun _ : ι ↦ (Δ[0] : SSet.{u})) r).app _ x = y := by
    have h : y ∈ (Subcomplex.range (𝟙 L)).obj (.op ⦋n⦌) := by simp
    rw [range_eq_iSup_sigma_ι] at h
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
    exact h
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  have hDι (r : ι) : Sigma.ι (fun _ : ι ↦ (Δ[0] : SSet.{u})) r ≫ join.inr _ _ ≫ D =
      const (d r) := by
    rw [← Category.assoc, ← join.inr_map, Category.assoc, hD, hf']
  refine ⟨join Δ[0] L, hasCardinalLT_N_join (hasCardinalLT_of_finite _ κ
    (Fact.out : κ.IsRegular).aleph0_le) (hasCardinalLT_N_of_jointly_surjective hι
      (fun _ ↦ hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le) _ fun _ ↦ hL), D,
    fun k ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨y, rfl⟩ | ⟨l, rfl⟩ := join.exists_eq_inl_or_inr k
    · left
      rw [← NatTrans.comp_app_apply, hD₀]
      simp
    · obtain ⟨r, y, rfl⟩ := hL l
      right
      refine ⟨r, ?_⟩
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hDι]
      simp
  · let k₀ : (join Δ[0] L) _⦋0⦌ := (join.inl _ _).app _ pt
    let k₁ (r : ι) : (join Δ[0] L) _⦋0⦌ := (Sigma.ι _ r ≫ join.inr _ _).app _ pt
    have hk₀ : D.app _ k₀ = c := by
      rw [← NatTrans.comp_app_apply, hD₀]
      simp
    have hk₁ (r : ι) : D.app _ (k₁ r) = d r := by
      rw [← NatTrans.comp_app_apply, Category.assoc, hDι]
      simp
    have hΔ {Z : SSet.{u}} (g : Δ[0] ⟶ Z) : g = const (g.app _ pt) := by
      rw [← yonedaEquiv_symm_zero, ← yonedaEquiv_comp, Category.id_comp, Equiv.symm_apply_apply]
    let ε (r : ι) : Edge k₀ (k₁ r) := join.coneEdgeEquiv (k₁ r) k₀
      ⟨join.map (𝟙 _) (Sigma.ι (fun _ : ι ↦ (Δ[0] : SSet.{u})) r), by
        rw [join.inl_map, Category.id_comp]
        exact hΔ _, by
        rw [join.inr_map]
        exact hΔ _⟩
    have hε (r : ι) : ((ε r).map D).edge = (e r).edge := by
      rw [Edge.map_edge, join.coneEdgeEquiv_apply_edge, ← yonedaEquiv_comp, Category.assoc, hD,
        Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
    refine ⟨(coslice.leg b k₀).ofEq hk₀ rfl, fun r ↦ (coslice.leg b (k₁ r)).ofEq (hk₁ r) rfl,
      fun r ↦ ?_⟩
    exact homMk_comp_homMk_eq_of_edge_eq (hε r) rfl rfl
      (homMk_comp_homMk (coslice.legMapCompStruct b (ε r)))

namespace slice

/-- Every object of a `κ`-accessible quasicategory receives a map from a `κ`-compact object. -/
lemma exists_isCardinalCompact {E : SSet.{u}} [Quasicategory E] [IsCardinalAccessible E κ]
    (x : E _⦋0⦌) : ∃ u : (slice (const x : Δ[0] ⟶ E)) _⦋0⦌,
      IsCardinalCompact ((slice.π _).app _ u) κ := by
  obtain ⟨J, _, _, p, a, -, hx⟩ :=
    IsCardinalAccessible.exists_isColimit_compactObjects (κ := κ) x
  obtain ⟨j⟩ := IsCardinalFiltered.nonempty (K := J) (κ := κ)
    (IsCardinalAccessible.isRegular (C := E) (κ := κ)).ne_zero
  refine ⟨(slice.homEquiv.symm ⟨(coslice.objEquiv a).val, hx⟩).app _ j, ?_⟩
  rw [← NatTrans.comp_app_apply, slice.comp_π, Equiv.apply_symm_apply,
    (coslice.objEquiv a).property]
  exact (mem_compactObjects_obj_zero_iff _).1 (p.app _ j).property

/-- **Improving maps from compact objects.** Let `x` be an object of a `κ`-accessible quasicategory
`E` with `κ`-small colimits, and let `Θ r : E ⟶ X r` be fewer than `κ` functors preserving
`κ`-filtered colimits, `κ`-small colimits and `κ`-compact objects, for an uncountable regular
cardinal `κ`. Let `Q r` be a class of objects of `(X r)_{/Θ r x}` closed under colimits of
sequences. Suppose that for every `κ`-compact `c ⟶ x`, the map `Θ r c ⟶ Θ r x` factors through a
`κ`-compact object in `Q r`. Then every `κ`-compact `c ⟶ x` factors through a `κ`-compact
`c' ⟶ x` whose images `Θ r c' ⟶ Θ r x` are in `Q r` for all `r`. -/
theorem exists_isCardinalCompact_forall (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    {ι : Type u} (hι : HasCardinalLT ι κ) {E : SSet.{u}} [Quasicategory E]
    [IsCardinalAccessible E κ] [HasCardinalSmallColimits E κ] {X : ι → SSet.{u}}
    [∀ r, Quasicategory (X r)] (Θ : ∀ r, E ⟶ X r)
    [∀ r, PreservesCardinalFilteredColimits (Θ r) κ] [∀ r, PreservesCardinalSmallColimits (Θ r) κ]
    (hΘ : ∀ r y, IsCardinalCompact y κ → IsCardinalCompact ((Θ r).app _ y) κ) (x : E _⦋0⦌)
    (T : ∀ r, slice (const x : Δ[0] ⟶ E) ⟶ slice (const ((Θ r).app _ x) : Δ[0] ⟶ X r))
    (hT : ∀ r, T r = slice.map (𝟙 _) (Θ r) (by rw [const_comp, Category.id_comp]))
    (Q : ∀ r, (slice (const ((Θ r).app _ x) : Δ[0] ⟶ X r)) _⦋0⦌ → Prop)
    (hQ : ∀ r u, IsCardinalCompact ((slice.π _).app _ u) κ → ∃ q,
      Nonempty (Edge ((T r).app _ u) q) ∧ Q r q ∧ IsCardinalCompact ((slice.π _).app _ q) κ)
    (hQs : ∀ r (s : infiniteSpine ⟶ slice (const ((Θ r).app _ x) : Δ[0] ⟶ X r)),
      (∀ k, Q r (s.app _ k)) → ∀ a, coslice.IsColimit s a → Q r ((coslice.π s).app _ a))
    (u : (slice (const x : Δ[0] ⟶ E)) _⦋0⦌) (hu : IsCardinalCompact ((slice.π _).app _ u) κ) :
    ∃ u', IsCardinalCompact ((slice.π _).app _ u') κ ∧ Nonempty (Edge u u') ∧
      ∀ r, Q r ((T r).app _ u') := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := E) (κ := κ)
  have hTπ (r) : T r ≫ slice.π _ = slice.π _ ≫ Θ r := by rw [hT, slice.map_π]
  have hcolim {K : SSet.{u}} (hK : HasCardinalLT K.N κ) (D : K ⟶ slice (const x : Δ[0] ⟶ E))
      (hD : ∀ k, IsCardinalCompact ((slice.π _).app _ (D.app _ k)) κ) :
      ∃ b, coslice.IsColimit (D ≫ slice.π _)
        ((coslice.map (𝟙 K) (slice.π _) (Category.id_comp _)).app _ b) ∧
        IsCardinalCompact ((slice.π _).app _ ((coslice.π D).app _ b)) κ := by
    obtain ⟨c, hc⟩ := HasCardinalSmallColimits.exists_isColimit κ hK (D ≫ slice.π _)
    obtain ⟨b, -, rfl⟩ := slice.exists_isColimit D c hc
    refine ⟨b, hc, ?_⟩
    have h := IsCardinalCompact.of_isColimit hK (d := D ≫ slice.π _) hD hc
    rwa [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply] at h
  refine exists_edge_forall_of_factorization T
    (fun u ↦ IsCardinalCompact ((slice.π _).app _ u) κ) Q ?_ ?_ ?_ hQs u hu
  · -- Common extensions are given by `κ`-small colimits.
    intro c hc d e hd
    obtain ⟨K, hK, D, hD, h⟩ := exists_star hι e
    obtain ⟨b, -, hb⟩ := hcolim hK D fun k ↦ by
      obtain hk | ⟨r, hk⟩ := hD k
      · rwa [hk]
      · rw [hk]
        exact hd r
    obtain ⟨e', m, hm⟩ := h b
    exact ⟨_, e', m, hb, hm⟩
  · -- Factorizations are found in a filtered diagram of compact objects with colimit `x`.
    intro r c hc
    obtain ⟨q, ⟨f⟩, hq, hq'⟩ := hQ r c hc
    obtain ⟨J, _, _, p, a, ha, hx⟩ :=
      IsCardinalAccessible.exists_isColimit_compactObjects (κ := κ) x
    let q' := slice.homEquiv.symm ⟨(coslice.objEquiv a).val, hx⟩
    have ha' := PreservesCardinalFilteredColimits.isColimit_map (f := Θ r) (κ := κ)
      (Category.id_comp _) ha
    have hx' : join.inr _ _ ≫ (coslice.objEquiv ((coslice.map (𝟙 J) (Θ r)
        (Category.id_comp _)).app _ a)).val = const ((Θ r).app _ x) := by
      rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, ← Category.assoc, hx,
        const_comp]
    have hqT : slice.homEquiv.symm ⟨_, hx'⟩ = q' ≫ T r := by
      apply slice.homEquiv.injective
      apply Subtype.ext
      rw [hT, slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        coslice.objEquiv_map_app_coe]
    have h₁ := isWeaklyContractible_comma_homEquiv_symm (κ := κ) ha hx c
    have h₂ (y) (hy : IsCardinalCompact ((slice.π _).app _ y) κ) :
        IsWeaklyContractible (comma (q' ≫ T r) y) := by
      rw [← hqT]
      exact isWeaklyContractible_comma_homEquiv_symm (κ := κ) ha' hx' y
    obtain ⟨j, e, g, h⟩ := exists_factorization_of_isCardinalFiltered (κ := κ) (p := q') (T := T r)
      h₁.nonempty (h₂ q hq').nonempty (h₂ _ (by
        rw [← NatTrans.comp_app_apply, hTπ, NatTrans.comp_app_apply]
        exact hΘ r _ hc)) f
    refine ⟨_, e, q, f, g, ?_, hq, h⟩
    rw [← NatTrans.comp_app_apply, slice.comp_π, Equiv.apply_symm_apply,
      (coslice.objEquiv a).property]
    exact (mem_compactObjects_obj_zero_iff _).1 (p.app _ j).property
  · -- Colimits of sequences are formed in `E`.
    intro s hs
    obtain ⟨a, ha, ha'⟩ := hcolim (infiniteSpine.hasCardinalLT_N hκ') s hs
    refine ⟨a, ha', fun r ↦ ?_⟩
    refine slice.isColimit_of_isColimit_map _ ?_
    have h : 𝟙 _ ≫ (s ≫ slice.π _) ≫ Θ r = (s ≫ T r) ≫ slice.π _ := by
      rw [Category.id_comp, Category.assoc, Category.assoc, hTπ]
    refine (PreservesCardinalSmallColimits.isColimit_map (f := Θ r) κ
      (infiniteSpine.hasCardinalLT_N hκ') h ha).of_val_eq ?_
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
      coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, Category.id_comp,
      Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, hTπ]

end slice

end SSet

end
