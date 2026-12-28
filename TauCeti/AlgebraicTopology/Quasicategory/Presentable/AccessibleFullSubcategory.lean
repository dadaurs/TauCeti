/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FullSubcategoryDensity
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom.Yoneda
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Compact
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.SmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Recognition
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Accessibility of full subcategories closed under colimits

Let `κ` be an uncountable regular cardinal, `E` a `κ`-accessible quasicategory with small colimits
and `R` a property of its objects which is closed under small colimits. Suppose that every map from
a `κ`-compact object to an object `x` with property `R` factors through a `κ`-compact object with
property `R`. Then the full subcategory on `R` is `κ`-accessible, and its `κ`-compact objects are
those which are `κ`-compact in `E` (`SSet.isCardinalAccessible_fullEnhancedSubcategory`).
-/

public section

universe w

open CategoryTheory Limits Simplicial

namespace SSet

open HomotopyCategory

variable {E : SSet.{w + 1}} [Quasicategory E] [HasColimitsOfSize.{w, w + 1} E]
  {R : E _⦋0⦌ → Prop}

section Closed

variable (hR : ∀ ⦃K : SSet.{w + 1}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (p : K ⟶ E)
  (c : (coslice p) _⦋0⦌), coslice.IsColimit p c → (∀ k, R (p.app _ k)) → R ((coslice.π p).app _ c))

include hR

omit [Quasicategory E] in
/-- A full subcategory closed under small colimits has small colimits. -/
theorem hasColimitsOfSize_fullEnhancedSubcategory :
    HasColimitsOfSize.{w, w + 1} (E.fullEnhancedSubcategory R : SSet) where
  exists_isColimit K p := by
    have := small_sigma_uliftFunctor.{w} K
    obtain ⟨c, hc⟩ := HasColimitsOfSize.exists_isColimit.{w, w + 1}
      (p ≫ (E.fullEnhancedSubcategory R).ι)
    obtain ⟨d, hd, -⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq R p c hc
      (hR _ c hc fun k ↦ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (p.app _ k).property)
    exact ⟨d, hd⟩

/-- The inclusion of a full subcategory closed under small colimits preserves them. -/
theorem preservesColimitsOfSize_fullEnhancedSubcategory_ι :
    PreservesColimitsOfSize.{w, w + 1} (E.fullEnhancedSubcategory R).ι where
  isColimit_map K p q h c hc := by
    have := small_sigma_uliftFunctor.{w} K
    obtain rfl : p ≫ (E.fullEnhancedSubcategory R).ι = q := by rw [← h, Category.id_comp]
    obtain ⟨t, ht⟩ := HasColimitsOfSize.exists_isColimit.{w, w + 1}
      (p ≫ (E.fullEnhancedSubcategory R).ι)
    exact (coslice.isColimit_map_fullEnhancedSubcategory_ι_iff R p t ht
      (hR _ t ht fun k ↦ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
        (p.app _ k).property) c).2 hc

/-- **Accessible full subcategories.** Let `κ` be an uncountable regular cardinal, `E` a
`κ`-accessible quasicategory with small colimits and `R` a property of its objects which is closed
under small colimits. If every map from a `κ`-compact object to an object with property `R` factors
through a `κ`-compact object with property `R`, then the full subcategory on `R` is `κ`-accessible,
and its objects are `κ`-compact exactly when they are `κ`-compact in `E`. -/
theorem isCardinalAccessible_fullEnhancedSubcategory {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) [IsCardinalAccessible E κ]
    (h : ∀ x, R x → ∀ u : (slice (const x : Δ[0] ⟶ E)) _⦋0⦌,
      IsCardinalCompact ((slice.π _).app _ u) κ → ∃ u',
        IsCardinalCompact ((slice.π _).app _ u') κ ∧ Nonempty (Edge u u') ∧
          R ((slice.π _).app _ u')) :
    IsCardinalAccessible (E.fullEnhancedSubcategory R : SSet) κ ∧
      ∀ x : (E.fullEnhancedSubcategory R : SSet) _⦋0⦌,
        IsCardinalCompact x κ ↔ IsCardinalCompact x.val κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} E κ
  have := hasColimitsOfSize_fullEnhancedSubcategory hR
  have := preservesColimitsOfSize_fullEnhancedSubcategory_ι hR
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1}
    (E.fullEnhancedSubcategory R : SSet) κ
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} E κ
  have := PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, w + 1}
    (E.fullEnhancedSubcategory R).ι κ
  have := IsCardinalAccessible.isLocallySmall (C := E) (κ := κ)
  have := isLocallySmall_fullEnhancedSubcategory.{w} E R
  have := IsCardinalAccessible.essentiallySmall_compactObjects E κ
  have hc (x : (E.fullEnhancedSubcategory R : SSet) _⦋0⦌) (hx : IsCardinalCompact x.val κ) :
      IsCardinalCompact x κ := hx.of_fullEnhancedSubcategory
  -- A small set of representatives of the compact objects with property `R`.
  obtain ⟨T, _, hT⟩ := exists_small_representatives.{w} (E.compactObjects κ : SSet)
  let T' := {t : T // ∃ x : (E.fullEnhancedSubcategory R : SSet) _⦋0⦌,
    IsCardinalCompact x.val κ ∧ Nonempty (mk x.val ≅ mk t.val.val)}
  let s : T' → (E.fullEnhancedSubcategory R : SSet) _⦋0⦌ := fun t ↦ t.property.choose
  have hs (t : T') : IsCardinalCompact (s t).val κ ∧ Nonempty (mk (s t).val ≅ mk t.val.val.val) :=
    t.property.choose_spec
  obtain ⟨h₁, h₂⟩ := isCardinalAccessible_of_isCardinalCompact_generators.{w, w + 1} hκ hκ'
    (Set.range s) (by
      rintro _ ⟨t, rfl⟩
      exact hc _ (hs t).1) fun y z e he ↦ by
    have key (x : (E.fullEnhancedSubcategory R : SSet) _⦋0⦌) : e.IsEquivalenceFrom x := by
      rw [← Edge.isEquivalenceFrom_map_fullEnhancedSubcategory_ι_iff]
      refine Edge.isEquivalenceFrom_of_forall_isCardinalCompact_and hκ
        (h _ ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property)) _ fun a ha hRa ↦ ?_
      let a' : (E.fullEnhancedSubcategory R : SSet) _⦋0⦌ :=
        ⟨a, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hRa⟩
      obtain ⟨t, ht, f, hf⟩ := hT ⟨a, (mem_compactObjects_obj_zero_iff _).2 ha⟩
      have i : mk a ≅ mk t.val :=
        (nonempty_iso_mk_iff.2 ⟨_, hf.map (E.compactObjects κ).ι⟩).some
      let t' : T' := ⟨⟨t, ht⟩, a', ha, ⟨i⟩⟩
      rw [Edge.isEquivalenceFrom_iff_of_iso _ (i ≪≫ (hs t').2.some.symm),
        Edge.isEquivalenceFrom_map_fullEnhancedSubcategory_ι_iff]
      exact he _ ⟨t', rfl⟩
    exact Edge.isEquivalence_of_isEquivalenceFrom (key y) (key z)
  refine ⟨h₁, fun x ↦ ⟨h₂ (fun x ↦ IsCardinalCompact x.val κ) ?_ ?_ ?_ x, hc x⟩⟩
  · rintro _ ⟨t, rfl⟩
    exact (hs t).1
  · rintro x y ⟨i⟩ hy
    obtain ⟨f, hf⟩ := nonempty_iso_mk_iff.1 ⟨i⟩
    exact (hf.map (E.fullEnhancedSubcategory R).ι).isCardinalCompact_iff.2 hy
  · intro K hK p c hp hc
    have := small_of_hasCardinalLT.{w, w + 1} hK
    have h' := PreservesColimitsOfSize.isColimit_map_of_small.{w, w + 1}
      (E.fullEnhancedSubcategory R).ι (Category.id_comp _) hc
    have h'' := IsCardinalCompact.of_isColimit (κ := κ) hK hp h'
    rwa [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply] at h''

end Closed

end SSet

end
