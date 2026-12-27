/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Reflection
import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.NaturalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors

/-!
# Small models of full subcategories

Let `C` be a quasicategory and `P` a predicate on its vertices such that the full subcategory on `P`
is locally small with essentially small homotopy category. It is then equivalent to a quasicategory
`L` in a smaller universe. We record what this gives for diagrams in `C`
(`SSet.exists_small_model_fullEnhancedSubcategory`): the resulting map `j : L ⟶ C` is fully
faithful, every small diagram with vertices in `P` is equivalent to one which factors through `L`,
and `j` creates the colimits whose vertex satisfies `P`.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet

open HomotopyCategory QCat

variable {C : SSet.{max w u}} [C.Quasicategory] (P : C _⦋0⦌ → Prop)

/-- **Small models of full subcategories.** Let `C` be a quasicategory such that the full
subcategory on `P` is locally small with essentially small homotopy category. Then there are a
quasicategory `L` in the smaller universe and a map `j : L ⟶ C` such that
* `j` induces weak homotopy equivalences of mapping spaces, and its values satisfy `P`;
* a cocone under a diagram in `L` can be chosen to be sent by `j` to a colimit cocone, whenever the
  image of the diagram has a colimit with vertex in `P`;
* a diagram `p` in `C` with vertices in `P`, indexed by the universe lift of `A`, has the same
  vertices of colimit cocones as the image of a diagram `A ⟶ L`;
* an edge between vertices satisfying `P` is isomorphic, as an arrow of the homotopy category, to
  the image of an edge of `L`. -/
theorem exists_small_model_fullEnhancedSubcategory
    [IsLocallySmall.{w} (C.fullEnhancedSubcategory P : SSet)]
    [EssentiallySmall.{w} (C.fullEnhancedSubcategory P : SSet).HomotopyCategory] :
    ∃ (L : SSet.{w}) (_ : L.Quasicategory) (j : uliftFunctor.{u}.obj L ⟶ C),
      (∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b j)) ∧
      (∀ a, P (j.app _ a)) ∧
      (∀ ⦃Y : SSet.{max w u}⦄ (g : Y ⟶ uliftFunctor.{u}.obj L),
        (∃ c, coslice.IsColimit (g ≫ j) c ∧ P ((coslice.π _).app _ c)) →
          ∃ b : join Y Δ[0] ⟶ uliftFunctor.{u}.obj L, join.inl Y Δ[0] ≫ b = g ∧
            coslice.IsColimit (join.inl Y Δ[0] ≫ b ≫ j) (coslice.objEquiv.symm ⟨b ≫ j, rfl⟩)) ∧
      (∀ ⦃A : SSet.{w}⦄ (p : uliftFunctor.{u}.obj A ⟶ C), (∀ k, P (p.app _ k)) →
        ∃ f : A ⟶ L, ∀ x : C _⦋0⦌,
          (∃ c, coslice.IsColimit (uliftFunctor.{u}.map f ≫ j) c ∧ (coslice.π _).app _ c = x) ↔
            ∃ c, coslice.IsColimit p c ∧ (coslice.π _).app _ c = x) ∧
      (∀ ⦃x y : C _⦋0⦌⦄ (e : Edge x y), P x → P y →
        ∃ (a b : (uliftFunctor.{u}.obj L) _⦋0⦌) (e' : Edge a b) (α : mk x ≅ mk (j.app _ a))
          (β : mk y ≅ mk (j.app _ b)), homMk e ≫ β.hom = α.hom ≫ homMk (e'.map j)) := by
  obtain ⟨L, hL, f, hf⟩ := exists_isCategoricalEquivalence_of_essentiallySmall.{w, u}
    (C.fullEnhancedSubcategory P : SSet)
  have hj (a b) : IsWeakHomotopyEquivalence
      (rightMappingSpace.map a b (f ≫ (C.fullEnhancedSubcategory P).ι)) := by
    have h₁ : IsWeakHomotopyEquivalence (rightMappingSpace.map a b f) :=
      hf.isWeakHomotopyEquivalence_rightMappingSpace_map a b
    rw [rightMappingSpace.map_comp]
    infer_instance
  have : IsFullyFaithful f := hf.isFullyFaithful
  refine ⟨L, hL, f ≫ (C.fullEnhancedSubcategory P).ι, hj,
    fun a ↦ (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (f.app _ a).property,
    fun Y g ⟨c, hc, hc'⟩ ↦ ?_,
    fun A p hp ↦ ?_, fun x y e hx hy ↦ ?_⟩
  · obtain ⟨c₀, hc₀, -⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq
      P (g ≫ f) c hc hc'
    obtain ⟨d, -, hd⟩ := hf.exists_isColimit g ⟨c₀, hc₀⟩
    have hd' := (coslice.isColimit_map_fullEnhancedSubcategory_ι_iff
      P (g ≫ f) c hc hc' _).2 hd
    obtain ⟨⟨b, rfl⟩, rfl⟩ := coslice.objEquiv.symm.surjective d
    refine ⟨b, rfl, ?_⟩
    refine cast (congrArg (coslice.IsColimit _) (coslice.objEquiv.injective ?_)) hd'
    ext1
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, join.map_id, Category.id_comp, Category.id_comp]
    rfl
  · obtain ⟨G, hG, ⟨a⟩, -⟩ := hf.exists_mutual_adjunction
    have := hG.isFullyFaithful
    obtain ⟨H, hH⟩ := a.exists_homotopy_counit_of_isFullyFaithful
    let p₀ : uliftFunctor.{u}.obj A ⟶ (C.fullEnhancedSubcategory P : SSet) :=
      Subcomplex.lift p ((range_le_fullEnhancedSubcategory_iff P p).2 hp)
    let H' := (H.precomp p₀).postcomp (C.fullEnhancedSubcategory P).ι
    refine ⟨uliftFunctor.{u}.preimage (p₀ ≫ G.hom), fun x ↦ ?_⟩
    rw [Functor.map_preimage]
    refine coslice.exists_isColimit_π_app_eq_iff_of_pointwiseEquivalence H' (fun k ↦ ?_) x
    rw [Homotopy.component_postcomp, Homotopy.component_precomp]
    exact (hH _).map _
  · have hs (x : C _⦋0⦌) (hx : P x) :
        ∃ a, Nonempty (mk x ≅ mk ((f ≫ (C.fullEnhancedSubcategory P).ι).app _ a)) := by
      obtain ⟨a, e, he⟩ := hf.exists_isEquivalence
        (⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hx⟩ :
          (C.fullEnhancedSubcategory P : SSet) _⦋0⦌)
      obtain ⟨i⟩ := nonempty_iso_mk_iff.2 ⟨_, he⟩
      exact ⟨a, ⟨((mapHomotopyCategory (C.fullEnhancedSubcategory P).ι).mapIso i).symm⟩⟩
    obtain ⟨a, ⟨α⟩⟩ := hs x hx
    obtain ⟨b, ⟨β⟩⟩ := hs y hy
    obtain ⟨t, ht⟩ := (mapHomotopyCategory (f ≫ (C.fullEnhancedSubcategory P).ι)).map_surjective
      (X := mk a) (Y := mk b) (α.inv ≫ homMk e ≫ β.hom)
    obtain ⟨e', rfl⟩ := homMk_surjective t
    refine ⟨a, b, e', α, β, ?_⟩
    exact (α.hom_inv_id_assoc _).symm.trans (congrArg (α.hom ≫ ·) ht.symm)

end SSet
