/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.SmallModel
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily

/-!
# Small sets of objects closed under small colimits

Let `C` be a locally small quasicategory with `μ`-small colimits, for a regular cardinal `μ`. We
show that every small set of vertices of `C` is contained in a small set `T` which is closed under
`μ`-small colimits: every diagram with vertices in `T` and fewer than `μ` nondegenerate simplices
has a colimit cocone with vertex in `T` (`SSet.exists_small_closed_under_cardinalSmallColimits`).
The set `T` is obtained by adding the vertices of colimits of `μ`-small diagrams `μ` times.

## References

* J. Lurie, *Higher Topos Theory*, §5.3.5 and §5.4.2.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet

variable {C : SSet.{max w u}} [C.Quasicategory] [IsLocallySmall.{w} C]

/-- The full subcategory on a small set of vertices of a locally small quasicategory has an
essentially small homotopy category. -/
theorem essentiallySmall_homotopyCategory_fullEnhancedSubcategory (S : Set (C _⦋0⦌)) [Small.{w} S] :
    EssentiallySmall.{w} (C.fullEnhancedSubcategory (· ∈ S) : SSet).HomotopyCategory := by
  have := isLocallySmall_fullEnhancedSubcategory.{w} C (· ∈ S)
  have := IsLocallySmall.locallySmall_homotopyCategory.{w}
    (C.fullEnhancedSubcategory (· ∈ S) : SSet)
  have : Small.{w} ((C.fullEnhancedSubcategory (· ∈ S) : SSet) _⦋0⦌) :=
    small_of_injective (fullEnhancedSubcategory.verticesEquiv (· ∈ S)).injective
  have : Small.{w} (C.fullEnhancedSubcategory (· ∈ S) : SSet).HomotopyCategory :=
    small_of_injective HomotopyCategory.objEquiv.injective
  infer_instance

variable {μ : Cardinal.{w}} [C.HasCardinalSmallColimits μ]

variable (μ) in
/-- The vertices of colimits of the `μ`-small diagrams with vertices in a small set can be chosen in
a small set. -/
private lemma exists_small_colimit_vertices (S : Set (C _⦋0⦌)) [Small.{w} S] :
    ∃ T : Set (C _⦋0⦌), Small.{w} T ∧
      (∀ ⦃Y : SSet.{max w u}⦄, HasCardinalLT Y.N μ → ∀ p : Y ⟶ C, (∀ y, p.app _ y ∈ S) →
        ∃ c, coslice.IsColimit p c ∧ (coslice.π p).app _ c ∈ T) ∧
      ∀ x ∈ T, ∃ (Y : SSet.{max w u}) (_ : HasCardinalLT Y.N μ) (p : Y ⟶ C)
        (c : (coslice p) _⦋0⦌), (∀ y, p.app _ y ∈ S) ∧ coslice.IsColimit p c ∧
          (coslice.π p).app _ c = x := by
  have := isLocallySmall_fullEnhancedSubcategory.{w} C (· ∈ S)
  have := essentiallySmall_homotopyCategory_fullEnhancedSubcategory.{w} S
  obtain ⟨L, _, j, -, hj, -, hL, -⟩ := exists_small_model_fullEnhancedSubcategory.{w, u} (· ∈ S)
  obtain ⟨ι, Y, hY⟩ := exists_small_family_of_hasCardinalLT.{w, u} μ
  let I := {z : Σ i, (Y i ⟶ L) // HasCardinalLT (uliftFunctor.{u}.obj (Y z.1)).N μ}
  choose c hc using fun z : I ↦ HasCardinalSmallColimits.exists_isColimit μ z.property
    (uliftFunctor.{u}.map z.val.2 ≫ j)
  refine ⟨Set.range fun z : I ↦ (coslice.π _).app _ (c z), inferInstance, fun X hX p hp ↦ ?_, ?_⟩
  · obtain ⟨i, ⟨e⟩⟩ := hY X hX
    obtain ⟨f, hf⟩ := hL (e.hom ≫ p) fun k ↦ hp _
    let z : I := ⟨⟨i, f⟩, (hasCardinalLT_N_iff_of_iso e).2 hX⟩
    obtain ⟨d, hd, hd'⟩ := (hf _).1 ⟨c z, hc z, rfl⟩
    have hq : e.inv ≫ (e.hom ≫ p) ≫ 𝟙 C = p := by simp
    refine ⟨(coslice.map e.inv (𝟙 C) hq).app _ d,
      (coslice.isColimit_map_iff_of_isIso _ _ _ _).2 hd, z, ?_⟩
    refine hd'.symm.trans ?_
    rw [← NatTrans.comp_app_apply, coslice.map_π, Category.comp_id]
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, z.property, _, c z, fun y ↦ hj _, hc z, rfl⟩

/-- **Closure under small colimits.** Let `C` be a locally small quasicategory with `μ`-small
colimits, for a regular cardinal `μ`. Every small set `S` of vertices of `C` is contained in a small
set `T` such that every `μ`-small diagram with vertices in `T` has a colimit cocone with vertex in
`T`. Moreover `T` is contained in every set which contains `S` and all vertices of colimit cocones
of `μ`-small diagrams with vertices in it. -/
theorem exists_small_closed_under_cardinalSmallColimits (hμ : μ.IsRegular) (S : Set (C _⦋0⦌))
    [Small.{w} S] : ∃ T : Set (C _⦋0⦌), Small.{w} T ∧ S ⊆ T ∧
      (∀ ⦃Y : SSet.{max w u}⦄, HasCardinalLT Y.N μ → ∀ p : Y ⟶ C, (∀ y, p.app _ y ∈ T) →
        ∃ c, coslice.IsColimit p c ∧ (coslice.π p).app _ c ∈ T) ∧
      ∀ Q : Set (C _⦋0⦌), S ⊆ Q → (∀ ⦃Y : SSet.{max w u}⦄, HasCardinalLT Y.N μ →
        ∀ (p : Y ⟶ C) (c : (coslice p) _⦋0⦌), (∀ y, p.app _ y ∈ Q) → coslice.IsColimit p c →
          (coslice.π p).app _ c ∈ Q) → T ⊆ Q := by
  have : Fact μ.IsRegular := ⟨hμ⟩
  have := Cardinal.noMaxOrder hμ.aleph0_le
  choose Φ hΦ₁ hΦ₂ hΦ₃ using fun (S : Set (C _⦋0⦌)) (_ : Small.{w} S) ↦
    exists_small_colimit_vertices.{w, u} μ S
  classical
  let Ψ (S : Set (C _⦋0⦌)) : Set (C _⦋0⦌) := if h : Small.{w} S then Φ S h else ∅
  have hΨ (S : Set (C _⦋0⦌)) (h : Small.{w} S) : Ψ S = Φ S h := dite_eq_left h
  -- Add the vertices of colimits `μ` times.
  let I := μ.ord.ToType
  let T : I → Set (C _⦋0⦌) := WellFoundedLT.fix fun a T ↦
    S ∪ ⋃ b : Set.Iio a, Ψ (T b.val b.property)
  have hT (a : I) : T a = S ∪ ⋃ b : Set.Iio a, Ψ (T b) := WellFoundedLT.fix_eq _ a
  have hsmall (a : I) : Small.{w} (T a) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      have (b : Set.Iio a) : Small.{w} (Ψ (T b)) := by
        rw [hΨ _ (ih b.val b.property)]
        exact hΦ₁ _ _
      rw [hT]
      infer_instance
  have hmono {a b : I} (h : a ≤ b) : T a ⊆ T b := by
    rw [hT a, hT b]
    exact Set.union_subset_union_right _ (Set.iUnion_subset fun c ↦
      Set.subset_iUnion (fun c : Set.Iio b ↦ Ψ (T c)) ⟨c.val, c.property.trans_le h⟩)
  refine ⟨⋃ a, T a, inferInstance, ?_, fun Y hY p hp ↦ ?_, fun Q hS hQ ↦ ?_⟩
  · obtain ⟨a⟩ : Nonempty I := by
      rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_toType, Cardinal.card_ord]
      exact hμ.pos.ne'
    exact (by rw [hT]; exact Set.subset_union_left : S ⊆ T a).trans (Set.subset_iUnion T a)
  · -- The vertices of a `μ`-small diagram appear before some stage.
    choose a ha using fun y ↦ Set.mem_iUnion.1 (hp y)
    have hY₀ : HasCardinalLT (Y _⦋0⦌) μ := hY.of_injective
      (fun y ↦ N.mk y (by rw [nonDegenerate_zero]; exact Set.mem_univ y)) fun y z h ↦ by
        have h' : SSet.S.mk y = SSet.S.mk z := congrArg N.toS h
        cases h'
        rfl
    obtain ⟨b, hb⟩ : ∃ b, ∀ y, a y ≤ b :=
      ⟨IsCardinalFiltered.max a hY₀, fun y ↦ leOfHom (IsCardinalFiltered.toMax a hY₀ y)⟩
    obtain ⟨c, hc, hc'⟩ := hΦ₂ _ (hsmall b) hY p fun y ↦ hmono (hb y) (ha y)
    obtain ⟨b', hb'⟩ := exists_gt b
    refine ⟨c, hc, Set.mem_iUnion.2 ⟨b', ?_⟩⟩
    rw [hT]
    exact Or.inr (Set.mem_iUnion.2 ⟨⟨b, hb'⟩, by rwa [hΨ _ (hsmall b)]⟩)
  · refine Set.iUnion_subset fun a ↦ ?_
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rw [hT]
      refine Set.union_subset hS (Set.iUnion_subset fun b x hx ↦ ?_)
      rw [hΨ _ (hsmall b)] at hx
      obtain ⟨Y, hY, p, c, hp, hc, rfl⟩ := hΦ₃ _ _ x hx
      exact hQ hY p c (fun y ↦ ih b.val b.property (hp y)) hc

end SSet
