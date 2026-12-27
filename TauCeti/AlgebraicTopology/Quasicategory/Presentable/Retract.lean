/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Preservation
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Generation
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.ReflectCompact
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom.Yoneda
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Recognition

/-!
# Accessibility of retracts

Let `i : X ⟶ Y` and `r : Y ⟶ X` be functors of quasicategories with small colimits which preserve
small colimits, such that `i ≫ r` is an equivalence. If `Y` is `κ`-accessible and `r` preserves
objects that `i` takes to `κ`-compact objects, then `X` is `κ`-accessible, and `i` and `r` preserve
and `i` reflects `κ`-compact objects.

## Main results

* `SSet.isCardinalAccessible_of_retract`.
-/

public section

open CategoryTheory Limits Simplicial

universe w

namespace SSet

open HomotopyCategory

/-- **Accessibility of retracts.** Let `κ` be an uncountable regular cardinal, and let `i : X ⟶ Y`
and `r : Y ⟶ X` be functors that preserve small colimits, such that `i ≫ r` is a categorical
equivalence and `Y` is `κ`-accessible. Let `P` be a property of the objects of `X` which is closed
under retracts, such that `i` takes the objects with property `P` to `κ`-compact objects and `r`
takes `κ`-compact objects to objects with property `P`. Then `X` is `κ`-accessible, and its
`κ`-compact objects are those with property `P`. -/
theorem isCardinalAccessible_of_retract {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) {X Y : QCat.{w + 1}} [IsLocallySmall.{w} X.obj]
    [HasColimitsOfSize.{w, w + 1} X.obj] [HasColimitsOfSize.{w, w + 1} Y.obj]
    [IsCardinalAccessible Y.obj κ] (i : X ⟶ Y) (r : Y ⟶ X)
    [PreservesColimitsOfSize.{w, w + 1} i.hom] [PreservesColimitsOfSize.{w, w + 1} r.hom]
    (hir : QCat.IsCategoricalEquivalence (i ≫ r)) {P : X.obj _⦋0⦌ → Prop}
    (hP : ∀ x y, Nonempty (Retract (mk x) (mk y)) → P y → P x)
    (hi : ∀ x, P x → IsCardinalCompact (i.hom.app _ x) κ)
    (hr : ∀ y, IsCardinalCompact y κ → P (r.hom.app _ y)) :
    IsCardinalAccessible X.obj κ ∧ ∀ x, IsCardinalCompact x κ ↔ P x := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} X.obj κ
  have := PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, w + 1} i.hom κ
  have hc (x : X.obj _⦋0⦌) (hx : P x) : IsCardinalCompact x κ :=
    have := hi x hx
    .of_isFullyFaithful_comp i.hom r.hom
      (hir.isWeakHomotopyEquivalence_rightMappingSpace_map) x
  -- Every object is a filtered colimit of the values of `r` at compact objects.
  have key (x : X.obj _⦋0⦌) : ∃ (K : SSet.{w + 1}) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌))
      (_ : K.IsCardinalFiltered κ) (p : K ⟶ X.obj) (a : (coslice p) _⦋0⦌),
      coslice.IsColimit p a ∧ Nonempty (mk ((coslice.π p).app _ a) ≅ mk x) ∧
        ∀ k, ∃ y, IsCardinalCompact y κ ∧ p.app _ k = r.hom.app _ y := by
    obtain ⟨x', e, he⟩ := hir.exists_isEquivalence x
    obtain ⟨K, _, _, p, a, ha, hx⟩ :=
      IsCardinalAccessible.exists_isColimit_compactObjects (κ := κ) (i.hom.app _ x')
    refine ⟨K, ‹_›, ‹_›, (p ≫ (Y.obj.compactObjects κ).ι) ≫ r.hom, _,
      PreservesColimitsOfSize.isColimit_map_of_small.{w, w + 1} r.hom (Category.id_comp _) ha,
      ?_, fun k ↦ ⟨_, (mem_compactObjects_obj_zero_iff _).1 (p.app _ k).property, rfl⟩⟩
    have h : (coslice.π _).app _ a = i.hom.app _ x' := by
      rw [coslice.π_app, hx, yonedaEquiv_const]
    refine ⟨eqToIso (congrArg mk ?_) ≪≫ (nonempty_iso_mk_iff.2 ⟨e, he⟩).some⟩
    rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply, h]
    rfl
  -- A small set of generators.
  have := IsCardinalAccessible.essentiallySmall_compactObjects Y.obj κ
  obtain ⟨T, _, hT⟩ := exists_small_representatives.{w} (Y.obj.compactObjects κ : SSet)
  have hT' (y : Y.obj _⦋0⦌) (hy : IsCardinalCompact y κ) :
      ∃ t : T, Nonempty (mk (r.hom.app _ y) ≅ mk (r.hom.app _ t.val.val)) := by
    obtain ⟨t, ht, f, hf⟩ := hT ⟨y, (mem_compactObjects_obj_zero_iff _).2 hy⟩
    exact ⟨⟨t, ht⟩, nonempty_iso_mk_iff.2 ⟨_, (hf.map (Y.obj.compactObjects κ).ι).map r.hom⟩⟩
  refine ⟨(isCardinalAccessible_of_isCardinalCompact_generators.{w, w + 1} hκ hκ'
    (Set.range fun t : T ↦ r.hom.app _ t.val.val) (by
      rintro _ ⟨t, rfl⟩
      exact hc _ (hr _ ((mem_compactObjects_obj_zero_iff _).1 t.val.property))) fun y z e he ↦ ?_).1,
    fun x ↦ ⟨fun hx ↦ ?_, hc x⟩⟩
  · have h (x : X.obj _⦋0⦌) : e.IsEquivalenceFrom x := by
      obtain ⟨K, _, _, p, a, ha, ⟨j⟩, hp⟩ := key x
      refine (Edge.isEquivalenceFrom_iff_of_iso e j).1 (.of_isColimit (fun k ↦ ?_) ha)
      obtain ⟨y, hy, hk⟩ := hp k
      obtain ⟨t, ⟨j⟩⟩ := hT' y hy
      rw [hk]
      exact (Edge.isEquivalenceFrom_iff_of_iso e j).2 (he _ ⟨t, rfl⟩)
    exact Edge.isEquivalence_of_isEquivalenceFrom (h y) (h z)
  · obtain ⟨K, _, _, p, a, ha, ⟨j⟩, hp⟩ := key x
    have := IsCardinalCompact.of_retract (κ := κ) (Retract.ofIso j)
    obtain ⟨k, ⟨ρ⟩⟩ := IsCardinalCompact.exists_retract κ ha
    obtain ⟨y, hy, hk⟩ := hp k
    exact hP _ _ ⟨(Retract.ofIso j.symm).trans ρ⟩ (hk ▸ hr y hy)

end SSet
