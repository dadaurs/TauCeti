/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.SmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SliceLifting
import TauCeti.AlgebraicTopology.Quasicategory.Localization.ColimitReflection
import TauCeti.AlgebraicTopology.Quasicategory.SmallClosure
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Small
import TauCeti.AlgebraicTopology.SimplicialSet.Shrink
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFactorization
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily

/-!
# Raising the accessibility cardinal

A `κ`-accessible quasicategory with small colimits is `μ`-accessible for every regular cardinal
`μ ≥ κ` (`SSet.IsCardinalAccessible.of_le`). In particular a presentable quasicategory is accessible
at arbitrarily large regular cardinals.

Let `S` be a small set of `κ`-compact objects which generates `C` under `κ`-filtered colimits, and
let `T` be a small set containing `S` which is closed under `μ`-small colimits
(`SSet.exists_small_closed_under_cardinalSmallColimits`). The members of `T` are `μ`-compact, since
`μ`-small colimits of `μ`-compact objects are `μ`-compact. Let `L` be a small model of the full
subcategory on `T`. Every object of `C` is the colimit of a small diagram `A ⟶ L ⟶ C`. We attach to
`A`, by a small object argument over `L`, cones on all `μ`-small diagrams, over the colimit cocones
in `L`. This gives a `μ`-filtered simplicial set over `L`
(`SSet.exists_isCardinalFiltered_isColimit`). It has the same colimit in `C`, because the
restriction of cones along `Y ⟶ Y ⋆ Δ[0]` over a colimit cocone has all lifts against
restrictions of cones.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.4.2.11 and 5.5.1.1.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet

/-- **Replacing a small diagram by a `μ`-filtered one.** Let `j : L ⟶ C` be a map from a small
simplicial set to a simplicial set, such that every diagram in `L` with fewer than `μ` nondegenerate
simplices has a cocone which `j` sends to a colimit cocone. Then every vertex of `C` which is the
colimit of a small diagram in `L` is also the colimit of a small `μ`-filtered diagram in `L`. -/
theorem exists_isCardinalFiltered_isColimit {C : SSet.{max w u}} {L : SSet.{w}}
    {j : uliftFunctor.{u}.obj L ⟶ C} {μ : Cardinal.{w}}
    (hcolim : ∀ ⦃Y : SSet.{max w u}⦄, HasCardinalLT Y.N μ → ∀ g : Y ⟶ uliftFunctor.{u}.obj L,
      ∃ b : join Y Δ[0] ⟶ uliftFunctor.{u}.obj L, join.inl Y Δ[0] ≫ b = g ∧
        coslice.IsColimit (join.inl Y Δ[0] ≫ b ≫ j) (coslice.objEquiv.symm ⟨b ≫ j, rfl⟩))
    {A : SSet.{w}} (f : A ⟶ L) {c : (coslice (uliftFunctor.{u}.map f ≫ j)) _⦋0⦌}
    (hc : coslice.IsColimit _ c) :
    ∃ (E : SSet.{w}) (p : E ⟶ L) (d : (coslice (uliftFunctor.{u}.map p ≫ j)) _⦋0⦌),
      (uliftFunctor.{u}.obj E).IsCardinalFiltered μ ∧ coslice.IsColimit _ d ∧
        (coslice.π _).app _ d = (coslice.π _).app _ c := by
  obtain ⟨ι, Y, hY⟩ := exists_small_family_of_hasCardinalLT.{w, u} μ
  have (a : ι) : Small.{w} (Σ n : ℕ, (uliftFunctor.{u}.obj (Y a)) _⦋n⦌) := by
    change Small.{w} (Σ n : ℕ, ULift.{u} ((Y a) _⦋n⦌))
    infer_instance
  have (n : ℕ) : Small.{w} ((Δ[0] : SSet.{max w u}) _⦋n⦌) :=
    small_of_injective stdSimplex.objEquiv.injective
  -- Cones are attached over the cocones which `j` sends to colimit cocones.
  obtain ⟨E, k, p, hkp, hp, hk⟩ := exists_small_factorization.{w, u}
    (fun a ↦ join.inl (uliftFunctor.{u}.obj (Y a)) Δ[0])
    (fun a b ↦ coslice.IsColimit (join.inl (uliftFunctor.{u}.obj (Y a)) Δ[0] ≫ b ≫ j)
      (coslice.objEquiv.symm ⟨b ≫ j, rfl⟩)) f
  have hE : (uliftFunctor.{u}.obj E).IsCardinalFiltered μ := ⟨fun Z hZ g ↦ by
    obtain ⟨a, ⟨e⟩⟩ := hY Z hZ
    obtain ⟨b, hb, hb'⟩ := hcolim ((hasCardinalLT_N_iff_of_iso e).2 hZ)
      (e.hom ≫ g ≫ uliftFunctor.{u}.map p)
    let sq : CommSq (e.hom ≫ g) (join.inl (uliftFunctor.{u}.obj (Y a)) Δ[0])
        (uliftFunctor.{u}.map p) b := ⟨by rw [Category.assoc]; exact hb.symm⟩
    have : sq.HasLift := hp a b hb' (e.hom ≫ g) sq
    exact ⟨join.map e.inv (𝟙 _) ≫ sq.lift, by
      rw [join.inl_map_assoc, sq.fac_left, e.inv_hom_id_assoc]⟩⟩
  have aux (q) (hq : uliftFunctor.{u}.map k ≫ uliftFunctor.{u}.map p ≫ j = q)
      (c : (coslice q) _⦋0⦌) (hc : coslice.IsColimit q c) :
      ∃ d, coslice.IsColimit (uliftFunctor.{u}.map p ≫ j) d ∧
        (coslice.π _).app _ d = (coslice.π _).app _ c := by
    subst hq
    refine exists_isColimit_π_app_eq_of_hasLift _ _ (fun m τ s t sq ht ↦ ?_) hc
    refine hk j _ (slice.π _) (fun a b hb s t sq ht ↦ ?_) s t sq ht
    exact slice.hasLift_inl_of_isColimit _ (b ≫ j) hb sq ht
  obtain ⟨d, hd, hd'⟩ := aux _ (by rw [← hkp, Functor.map_comp, Category.assoc]) c hc
  exact ⟨E, p, d, hE, hd, hd'⟩

/-- **A criterion for accessibility.** Let `C` be a locally small quasicategory with `μ`-filtered
colimits, and let `P` be a class of `μ`-compact objects whose full subcategory has an essentially
small homotopy category. Suppose that every `μ`-small diagram with vertices in `P` has a colimit with
vertex in `P`, and that every object is the colimit of a small diagram with vertices in `P`. Then `C`
is `μ`-accessible, and it is generated under `μ`-filtered colimits by the objects in `P`. -/
theorem isCardinalAccessible_of_exists_isColimit (C : SSet.{max w u}) [C.Quasicategory]
    {μ : Cardinal.{w}} (hμ : μ.IsRegular) [IsLocallySmall.{w} C] [HasCardinalFilteredColimits C μ]
    (P : C _⦋0⦌ → Prop) [EssentiallySmall.{w} (C.fullEnhancedSubcategory P : SSet).HomotopyCategory]
    (hP : ∀ x, P x → IsCardinalCompact x μ)
    (hcolim : ∀ ⦃Y : SSet.{max w u}⦄, HasCardinalLT Y.N μ → ∀ p : Y ⟶ C, (∀ y, P (p.app _ y)) →
      ∃ c, coslice.IsColimit p c ∧ P ((coslice.π p).app _ c))
    (hgen : ∀ x : C _⦋0⦌, ∃ K : SSet.{max w u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧
      ∃ p : K ⟶ C, (∀ k, P (p.app _ k)) ∧ ∃ c, coslice.IsColimit p c ∧
        Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk ((coslice.π p).app _ c))) :
    IsCardinalAccessible C μ ∧ GeneratesUnderCardinalFilteredColimits {x | P x} μ := by
  have := isLocallySmall_fullEnhancedSubcategory.{w} C P
  obtain ⟨L, _, j, -, hj, hcolim', hL, -⟩ :=
    exists_small_model_fullEnhancedSubcategory.{w, u} P
  have : Small.{w} ((uliftFunctor.{u}.obj L) _⦋0⦌) :=
    inferInstanceAs (Small.{w} (ULift.{u} (L _⦋0⦌)))
  have h : GeneratesUnderCardinalFilteredColimits (Set.range (j.app _)) μ := by
    refine (generatesUnderCardinalFilteredColimits_iff _ μ).2 fun x ↦ ?_
    obtain ⟨K, _, p, hp, c, hc, ⟨i⟩⟩ := hgen x
    obtain ⟨A, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} K
    obtain ⟨f, hf⟩ := hL (e.hom ≫ p) (fun k ↦ hp _)
    have he : e.hom ≫ p ≫ 𝟙 C = e.hom ≫ p := by simp
    obtain ⟨c', hc', hcc'⟩ := (hf ((coslice.π p).app _ c)).2
      ⟨(coslice.map e.hom (𝟙 C) he).app _ c, (coslice.isColimit_map_iff_of_isIso _ _ _ _).2 hc, by
        rw [← NatTrans.comp_app_apply, coslice.map_π, Category.comp_id]⟩
    obtain ⟨E, q, d, hE, hd, hd'⟩ := exists_isCardinalFiltered_isColimit
      (fun Y hY g ↦ hcolim' g (hcolim hY _ fun y ↦ hj _)) f hc'
    refine ⟨uliftFunctor.{u}.obj E, ?_, hE, _, fun k ↦ ⟨_, rfl⟩, d, hd, ⟨?_⟩⟩
    · change Small.{w} (Σ n : ℕ, ULift.{u} (E _⦋n⦌))
      infer_instance
    · exact i ≪≫ eqToIso (congrArg HomotopyCategory.mk (hd'.trans hcc').symm)
  refine ⟨⟨hμ, inferInstance, inferInstance, Set.range (j.app _), inferInstance, ?_, h⟩,
    (generatesUnderCardinalFilteredColimits_iff _ μ).2 fun x ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hP _ (hj a)
  · obtain ⟨K, h₁, h₂, p, hp, h₃⟩ := (generatesUnderCardinalFilteredColimits_iff _ μ).1 h x
    refine ⟨K, h₁, h₂, p, fun k ↦ ?_, h₃⟩
    obtain ⟨a, ha⟩ := hp k
    exact ha ▸ hj a

/-- **Raising the accessibility cardinal.** A `κ`-accessible quasicategory with small colimits is
`μ`-accessible for every regular cardinal `μ ≥ κ`. -/
theorem IsCardinalAccessible.of_le (C : SSet.{max w u}) [C.Quasicategory] {κ μ : Cardinal.{w}}
    [IsCardinalAccessible C κ] [HasColimitsOfSize.{w, u} C] (h : κ ≤ μ) (hμ : μ.IsRegular) :
    IsCardinalAccessible C μ := by
  have : Fact μ.IsRegular := ⟨hμ⟩
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C) (κ := κ)
  have := HasCardinalFilteredColimits.of_le C h
  obtain ⟨S, _, hS, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
  obtain ⟨T, _, hST, hT, hT'⟩ :=
    exists_small_closed_under_cardinalSmallColimits.{w, u} hμ S
  have hTc : T ⊆ {x | IsCardinalCompact x μ} := hT' _
    (fun x hx ↦ have := hS x hx; .of_le x h) fun Y hY p c hp hc ↦ .of_isColimit hY hp hc
  have := essentiallySmall_homotopyCategory_fullEnhancedSubcategory.{w} T
  refine (isCardinalAccessible_of_exists_isColimit.{w, u} C hμ (· ∈ T) (fun x hx ↦ hTc hx) hT
    fun x ↦ ?_).1
  obtain ⟨K, _, _, p, hp, c, hc, i⟩ := (generatesUnderCardinalFilteredColimits_iff S κ).1 hg x
  exact ⟨K, inferInstance, p, fun k ↦ hST (hp k), c, hc, i⟩

/-- **Compact generators.** A locally small quasicategory `C` with small colimits is `μ`-accessible as
soon as every object is the colimit of a small diagram whose vertices belong to a class `P` of
`μ`-compact objects with essentially small full subcategory. -/
theorem isCardinalAccessible_of_isCardinalCompact (C : SSet.{max w u}) [C.Quasicategory]
    {μ : Cardinal.{w}} (hμ : μ.IsRegular) [IsLocallySmall.{w} C] [HasColimitsOfSize.{w, u} C]
    (P : C _⦋0⦌ → Prop) [EssentiallySmall.{w} (C.fullEnhancedSubcategory P : SSet).HomotopyCategory]
    (hP : ∀ x, P x → IsCardinalCompact x μ)
    (hgen : ∀ x : C _⦋0⦌, ∃ K : SSet.{max w u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧
      ∃ p : K ⟶ C, (∀ k, P (p.app _ k)) ∧ ∃ c, coslice.IsColimit p c ∧
        Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk ((coslice.π p).app _ c))) :
    IsCardinalAccessible C μ := by
  have : Fact μ.IsRegular := ⟨hμ⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} C μ
  have := isLocallySmall_fullEnhancedSubcategory.{w} C P
  obtain ⟨L, _, j, -, hj, -, hL, -⟩ := exists_small_model_fullEnhancedSubcategory.{w, u} P
  have : Small.{w} ((uliftFunctor.{u}.obj L) _⦋0⦌) :=
    inferInstanceAs (Small.{w} (ULift.{u} (L _⦋0⦌)))
  obtain ⟨T, _, hST, hT, hT'⟩ :=
    exists_small_closed_under_cardinalSmallColimits.{w, u} hμ (Set.range (j.app (op ⦋0⦌)))
  have hTc : T ⊆ {x | IsCardinalCompact x μ} := hT' _
    (by rintro _ ⟨a, rfl⟩; exact hP _ (hj a)) fun Y hY p c hp hc ↦ .of_isColimit hY hp hc
  have := essentiallySmall_homotopyCategory_fullEnhancedSubcategory.{w} T
  refine (isCardinalAccessible_of_exists_isColimit.{w, u} C hμ (· ∈ T) (fun x hx ↦ hTc hx) hT
    fun x ↦ ?_).1
  obtain ⟨K, _, p, hp, c, hc, ⟨i⟩⟩ := hgen x
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} K
  obtain ⟨f, hf⟩ := hL (e.hom ≫ p) (fun k ↦ hp _)
  have he : e.hom ≫ p ≫ 𝟙 C = e.hom ≫ p := by simp
  obtain ⟨c', hc', hcc'⟩ := (hf ((coslice.π p).app _ c)).2
    ⟨(coslice.map e.hom (𝟙 C) he).app _ c, (coslice.isColimit_map_iff_of_isIso _ _ _ _).2 hc, by
      rw [← NatTrans.comp_app_apply, coslice.map_π, Category.comp_id]⟩
  refine ⟨uliftFunctor.{u}.obj A, ?_, _, fun k ↦ hST ⟨_, rfl⟩, c', hc', ⟨?_⟩⟩
  · change Small.{w} (Σ n : ℕ, ULift.{u} (A _⦋n⦌))
    infer_instance
  · exact i ≪≫ eqToIso (congrArg HomotopyCategory.mk hcc'.symm)

/-- A presentable quasicategory is accessible at arbitrarily large regular cardinals. More
precisely, it is accessible at every regular cardinal above a suitable one. -/
theorem IsPresentable.exists_forall_isCardinalAccessible (C : SSet.{max w u}) [C.Quasicategory]
    [IsPresentable.{w, u} C] : ∃ κ : Cardinal.{w}, κ.IsRegular ∧
      ∀ μ : Cardinal.{w}, κ ≤ μ → μ.IsRegular → IsCardinalAccessible C μ := by
  obtain ⟨κ, _⟩ := IsAccessible.exists_cardinal.{w} (C := C)
  exact ⟨κ, IsCardinalAccessible.isRegular C, fun _ h hμ ↦ .of_le C h hμ⟩

end SSet
