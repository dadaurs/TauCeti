/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Cocone
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Slice

/-!
# Colimits of compact objects with a property

Let `E` be a `κ`-accessible quasicategory with `κ`-small colimits, `R` a property of its objects and
`x` an object. If every map `c ⟶ x` from a `κ`-compact object factors through a `κ`-compact object
with property `R`, then `x` is a colimit of `κ`-compact objects with property `R`
(`SSet.exists_isColimit_isCardinalCompact_and`).

By density `x` is the colimit of the `κ`-compact objects over `x`, and those with property `R` form
a final full subcategory: a finite diagram has a cocone, since `κ`-compact objects are closed under
finite colimits, and its apex maps to an object with property `R`.
-/

public section

universe w u

open CategoryTheory Limits Simplicial

namespace SSet

variable {κ : Cardinal.{w}} {E : SSet.{u}} [Quasicategory E]

/-- Cocones can be pushed forward along an edge starting at their apex. -/
private lemma coslice.exists_edge_π_app_eq {K : SSet.{u}} {p : K ⟶ E}
    (c : (coslice p) _⦋0⦌) {s : E _⦋0⦌} (e : E.Edge ((π p).app _ c) s) :
    ∃ c' : (coslice p) _⦋0⦌, (π p).app _ c' = s := by
  obtain ⟨c', h, -⟩ := LeftFibration.exists_edge_lift (π p) e
  exact ⟨c', h⟩

/-- **Colimits of compact objects with a property.** Let `x` be an object of a `κ`-accessible
quasicategory with `κ`-small colimits, for a regular cardinal `κ`, and `R` a property of objects. If
every map `u : c ⟶ x` from a `κ`-compact object maps to a map `c' ⟶ x` from a `κ`-compact object
with property `R`, then `x` is the apex of a colimit cocone of `κ`-compact objects with property
`R`. -/
theorem exists_isColimit_isCardinalCompact_and (hκ : κ.IsRegular) [IsCardinalAccessible E κ]
    [HasCardinalSmallColimits E κ] {R : E _⦋0⦌ → Prop} {x : E _⦋0⦌}
    (h : ∀ u : (slice (const x : Δ[0] ⟶ E)) _⦋0⦌, IsCardinalCompact ((slice.π _).app _ u) κ →
      ∃ u', IsCardinalCompact ((slice.π _).app _ u') κ ∧ Nonempty (Edge u u') ∧
        R ((slice.π _).app _ u')) :
    ∃ (J : SSet.{u}) (p : J ⟶ E) (c : (coslice p) _⦋0⦌), coslice.IsColimit p c ∧
      (coslice.π p).app _ c = x ∧ ∀ j, IsCardinalCompact (p.app _ j) κ ∧ R (p.app _ j) := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := E) (κ := κ)
  -- The density theorem, for the compact objects as a full subcategory.
  have hx : coslice.IsColimit _ (leftComma.pointwiseCocone
      (E.fullEnhancedSubcategory (IsCardinalCompact · κ)).ι x (𝟙 E)) := by
    have key {S : E.Subcomplex} (hS : S = E.compactObjects κ) :
        coslice.IsColimit _ (leftComma.pointwiseCocone S.ι x (𝟙 E)) := by
      subst hS
      exact IsCardinalAccessible.isColimit_pointwiseCocone_id x
    exact key (compactObjects_eq _ _).symm
  let P : (slice (const x : Δ[0] ⟶ E)) _⦋0⦌ → Prop := fun u ↦
    IsCardinalCompact ((slice.π _).app _ u) κ
  let J := (slice (const x : Δ[0] ⟶ E)).fullEnhancedSubcategory P
  let i : leftComma (E.fullEnhancedSubcategory (IsCardinalCompact · κ)).ι x ≅ (J : SSet.{u}) :=
    leftComma.fullEnhancedSubcategoryIso _ x
  let J' := (J : SSet.{u}).fullEnhancedSubcategory fun j ↦ R ((slice.π _).app _ j.val)
  have hJ : IsFinal J'.ι := isFinal_fullEnhancedSubcategory_ι_of_finite fun K _ d ↦ by
    have hd (k : K _⦋0⦌) : P (d.app _ k).val :=
      (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (d.app _ k).property
    have hK : HasCardinalLT K.N κ := hasCardinalLT_of_finite _ κ hκ.aleph0_le
    obtain ⟨c, hc⟩ := HasCardinalSmallColimits.exists_isColimit κ hK ((d ≫ J.ι) ≫ slice.π _)
    obtain ⟨b, -, rfl⟩ := slice.exists_isColimit (d ≫ J.ι) c hc
    have hb' : P ((coslice.π _).app _ b) := by
      have h := IsCardinalCompact.of_isColimit hK (d := (d ≫ J.ι) ≫ slice.π _) hd hc
      rwa [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply] at h
    obtain ⟨u', hu', ⟨e⟩, hR⟩ := h _ hb'
    obtain ⟨b', hb'⟩ := coslice.exists_edge_π_app_eq b e
    obtain ⟨a, ha⟩ := coslice.exists_map_fullEnhancedSubcategory_ι_eq P d b' (by rwa [hb'])
    refine ⟨a, ?_⟩
    have h' : ((coslice.π d).app _ a).val = u' := by
      rw [← hb', ← ha, ← NatTrans.comp_app_apply, coslice.map_π]
      rfl
    rwa [h']
  have hi : IsFinal (J'.ι ≫ i.inv) :=
    (isFinal_postcomp_iff_of_rlp_monomorphisms
      ((MorphismProperty.monomorphisms SSet.{u}).rlp.of_isIso i.inv)).2 hJ
  refine ⟨J', _, _, (coslice.isColimit_map_iff_of_isFinal hi rfl _).2 hx, ?_, fun j ↦ ?_⟩
  · rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply,
      leftComma.π_pointwiseCocone]
    rfl
  · have hπ : i.inv ≫ leftComma.π _ x ≫ (E.fullEnhancedSubcategory (IsCardinalCompact · κ)).ι =
        J.ι ≫ slice.π _ := by
      rw [(leftComma.isPullback _ x).w, Iso.inv_comp_eq,
        leftComma.fullEnhancedSubcategoryIso_hom_ι_assoc]
    have hj : (J'.ι ≫ J.ι ≫ slice.π _).app _ j = (slice.π _).app _ j.val.val := rfl
    rw [Category.comp_id, Category.comp_id, Category.assoc, hπ, hj]
    exact ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 j.val.property,
      (mem_fullEnhancedSubcategory_obj_zero_iff
        (fun j : (J : SSet.{u}) _⦋0⦌ ↦ R ((slice.π _).app _ j.val)) _).1 j.property⟩

/-- **Compact objects with a property detect equivalences.** In the situation of
`SSet.exists_isColimit_isCardinalCompact_and`, an edge which is an equivalence as seen from all
`κ`-compact objects with property `R` is one as seen from `x`. -/
theorem Edge.isEquivalenceFrom_of_forall_isCardinalCompact_and (hκ : κ.IsRegular)
    [IsCardinalAccessible E κ] [HasCardinalSmallColimits E κ] {R : E _⦋0⦌ → Prop} {x : E _⦋0⦌}
    (h : ∀ u : (slice (const x : Δ[0] ⟶ E)) _⦋0⦌, IsCardinalCompact ((slice.π _).app _ u) κ →
      ∃ u', IsCardinalCompact ((slice.π _).app _ u') κ ∧ Nonempty (Edge u u') ∧
        R ((slice.π _).app _ u')) {y z : E _⦋0⦌} (e : Edge y z)
    (he : ∀ a, IsCardinalCompact a κ → R a → e.IsEquivalenceFrom a) : e.IsEquivalenceFrom x := by
  obtain ⟨J, p, c, hc, rfl, hp⟩ := exists_isColimit_isCardinalCompact_and hκ h
  exact .of_isColimit (fun j ↦ he _ (hp j).1 (hp j).2) hc

end SSet

end
