/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.FilteredColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Orthogonality
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Accessible
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.SmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex
import TauCeti.AlgebraicTopology.Quasicategory.Localization.CompactBounds
import TauCeti.AlgebraicTopology.Quasicategory.Localization.SmallReflection
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RaiseCardinal
import TauCeti.AlgebraicTopology.SimplicialSet.Shrink

/-!
# Accessible localizations of presentable quasicategories

Let `C` be a presentable quasicategory and `W` a small set of edges of `C`. We show that the full
subcategory of `W`-local objects is reflective and presentable, and that its reflector is the
localization of `C` at the edges which the local objects see as equivalences
(HTT, Proposition 5.5.4.15).

By raising the accessibility cardinal of `C` (`SSet.IsCardinalAccessible.of_le`) we may assume that
`C` is `κ`-accessible and that the endpoints of the edges in `W` are `κ`-compact. In this situation
`W` need not be small. We replace the `κ`-compact objects by a small quasicategory `L`. Every object
of `C` is the colimit of a small diagram in `L`, every edge in `W` is equivalent to the image of an
edge of `L`, and diagrams in `L` with fewer than `κ` nondegenerate simplices have colimits, which
`L ⟶ C` preserves. So the reflections exist by
`SSet.exists_isInitialVertex_comma_localObjects_of_small`.

## Main results

For a small set `W` of edges of a presentable quasicategory `C`:

* `SSet.IsPresentable.exists_adjunction_localIncl`: the inclusion of the local objects has a left
  adjoint which restricts to the identity on them.
* `SSet.IsPresentable.isPresentable_localObjects`: the local objects form a presentable
  quasicategory.
* `SSet.IsPresentable.isAccessibleFunctor_localObjects_ι`: their inclusion is accessible.
* `SSet.IsPresentable.exists_isLocalization_localEquivalences`: the reflector is the localization of
  `C` at the local equivalences.
* `SSet.QCat.subset_invertedEdges_iff_localEquivalences_subset`: a functor preserving small
  colimits inverts `W` exactly when it inverts the local equivalences (HTT 5.5.4.20).

The versions for a class of edges between `κ`-compact objects are in the namespace
`SSet.HasCompactEndpoints`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.5.4.2, 5.5.4.15 and 5.5.4.20.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet

open HomotopyCategory QCat

variable {C : SSet.{max w u}} [C.Quasicategory] {κ : Cardinal.{w}}

variable (C κ) in
/-- A small model `L` of the `κ`-compact objects, with the properties used in the small object
argument. -/
private lemma exists_small_model [IsCardinalAccessible C κ] [HasColimitsOfSize.{w, u} C] :
    ∃ (L : SSet.{w}) (_ : L.Quasicategory) (j : uliftFunctor.{u}.obj L ⟶ C),
      (∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b j)) ∧
      (∀ a, IsCardinalCompact (j.app _ a) κ) ∧
      (∀ ⦃Y : SSet.{max w u}⦄, HasCardinalLT Y.N κ → ∀ g : Y ⟶ uliftFunctor.{u}.obj L,
        ∃ b : join Y Δ[0] ⟶ uliftFunctor.{u}.obj L, join.inl Y Δ[0] ≫ b = g ∧
          coslice.IsColimit (join.inl Y Δ[0] ≫ b ≫ j) (coslice.objEquiv.symm ⟨b ≫ j, rfl⟩)) ∧
      (∀ x : C _⦋0⦌, ∃ (A : SSet.{w}) (f : A ⟶ L) (c : (coslice (uliftFunctor.{u}.map f ≫ j)) _⦋0⦌),
        coslice.IsColimit _ c ∧ (coslice.π _).app _ c = x) ∧
      (∀ ⦃x y : C _⦋0⦌⦄ (e : Edge x y), IsCardinalCompact x κ → IsCardinalCompact y κ →
        ∃ (a b : (uliftFunctor.{u}.obj L) _⦋0⦌) (e' : Edge a b) (α : mk x ≅ mk (j.app _ a))
          (β : mk y ≅ mk (j.app _ b)), homMk e ≫ β.hom = α.hom ≫ homMk (e'.map j)) := by
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  have := isLocallySmall_fullEnhancedSubcategory.{w} C (IsCardinalCompact · κ)
  have : EssentiallySmall.{w}
      (C.fullEnhancedSubcategory (IsCardinalCompact · κ) : SSet).HomotopyCategory := by
    rw [← compactObjects_eq]
    exact IsCardinalAccessible.essentiallySmall_compactObjects C κ
  obtain ⟨L, hL, j, hj, hκ, hcolim, hd, he⟩ :=
    exists_small_model_fullEnhancedSubcategory.{w, u} (C := C) (IsCardinalCompact · κ)
  refine ⟨L, hL, j, hj, hκ, fun Y hY g ↦ hcolim g
    (IsCardinalAccessible.exists_isColimit_isCardinalCompact hY _ fun y ↦ hκ _), fun x ↦ ?_, he⟩
  obtain ⟨S, -, hS, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
  obtain ⟨K, _, _, p, hp, c, hc, ⟨i⟩⟩ := (generatesUnderCardinalFilteredColimits_iff S κ).1 hg x
  obtain ⟨c, hc, rfl⟩ := hc.exists_π_app_eq i.symm
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} K
  obtain ⟨f, hf⟩ := hd (e.hom ≫ p) fun k ↦ hS _ (hp _)
  have h : e.hom ≫ p ≫ 𝟙 C = e.hom ≫ p := by simp
  obtain ⟨c', hc'⟩ := (hf ((coslice.π p).app _ c)).2
    ⟨(coslice.map e.hom (𝟙 C) h).app _ c, (coslice.isColimit_map_iff_of_isIso _ _ _ _).2 hc, by
      rw [← NatTrans.comp_app_apply, coslice.map_π, Category.comp_id]⟩
  exact ⟨A, f, c', hc'⟩

variable [IsCardinalAccessible C κ] [HasColimitsOfSize.{w, u} C] {W : Set (C _⦋1⦌)}

/-- **Reflections onto local objects.** Let `C` be a `κ`-accessible quasicategory with small
colimits and `W` a class of edges between `κ`-compact objects. Then every object of `C` has a
reflection in the full subcategory of `W`-local objects. -/
theorem HasCompactEndpoints.exists_isInitialVertex_comma_localObjects
    (hW : HasCompactEndpoints W κ) (x : C _⦋0⦌) :
    ∃ z, (comma (localObjects W).ι x).IsInitialVertex z := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C) (κ := κ)
  obtain ⟨L, _, j, hj, hκ, hcolim, hx, he⟩ := exists_small_model.{w, u} C κ
  -- The edges of the small model which the local objects see as equivalences.
  let V : Set ((uliftFunctor.{u}.obj L) _⦋1⦌) :=
    {s | j.app _ s ∈ localEquivalences (localObjects W)}
  have hV : localObjects (j.app _ '' V) = localObjects W := by
    refine le_antisymm ((le_localObjects_iff _ _).2 fun s hs x y e hxy z hz ↦ ?_) ?_
    · subst hxy
      obtain ⟨hx, hy⟩ := hW e hs
      obtain ⟨a, b, e', α, β, h⟩ := he e hx hy
      rw [rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_of_iso z α.hom β.hom h]
      refine (mem_localObjects_obj_zero_iff _).1 hz (e'.map j) ⟨e'.edge, ?_, rfl⟩
      rintro a' b' e'' he' z' hz'
      obtain rfl := (e'.map j).src_eq.symm.trans
        ((congrArg (C.δ 1) he'.symm).trans e''.src_eq)
      obtain rfl := (e'.map j).tgt_eq.symm.trans
        ((congrArg (C.δ 0) he'.symm).trans e''.tgt_eq)
      obtain rfl : e'' = e'.map j := Edge.ext he'
      exact (rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_of_iso z' α.hom β.hom h).1
        ((mem_localObjects_obj_zero_iff _).1 hz' e hs)
    · rw [le_localObjects_iff]
      rintro _ ⟨s, hs, rfl⟩
      exact hs
  obtain ⟨A, f, c, hc, rfl⟩ := hx x
  rw [← hV]
  exact exists_isInitialVertex_comma_localObjects_of_small hj hκ hcolim V f hc

end SSet

namespace SSet.HasCompactEndpoints

open QCat

variable {C : QCat.{max w u}} {κ : Cardinal.{w}} [IsCardinalAccessible C.obj κ]
  [HasColimitsOfSize.{w, u} C.obj] {W : Set (C.obj _⦋1⦌)}

/-- **The local objects are reflective.** Let `C` be a `κ`-accessible quasicategory with small
colimits and `W` a class of edges between `κ`-compact objects. The inclusion of the full
subcategory of `W`-local objects has a left adjoint, which restricts to the identity. -/
theorem exists_adjunction_localIncl (hW : HasCompactEndpoints W κ) :
    ∃ (F : C ⟶ locals W) (_ : Bicategory.Adjunction F (localIncl W)),
      (localObjects W).ι ≫ F.hom = 𝟙 _ :=
  exists_adjunction_fullEnhancedSubcategory_ι fun x _ ↦
    hW.exists_isInitialVertex_comma_localObjects x

/-- **Accessible localizations are presentable.** Let `C` be a `κ`-accessible quasicategory with
small colimits and `W` a class of edges between `κ`-compact objects. The full subcategory of
`W`-local objects is presentable. -/
theorem isPresentable_localObjects (hW : HasCompactEndpoints W κ) :
    IsPresentable.{w, u} (localObjects W : SSet) := by
  obtain ⟨F, adj, -⟩ := hW.exists_adjunction_localIncl
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := κ)
  have : PreservesCardinalFilteredColimits (localIncl W).hom κ :=
    hW.preservesCardinalFilteredColimits
  have : IsFullyFaithful (localIncl W).hom := inferInstanceAs (IsFullyFaithful (localObjects W).ι)
  exact adj.isPresentable_of_isFullyFaithful_right κ

/-- **The universal property of accessible localizations.** The reflector onto the `W`-local
objects is the localization of `C` at the local equivalences, that is at the edges which every
`W`-local object sees as equivalences. These include the edges in `W`. -/
theorem exists_isLocalization_localEquivalences (hW : HasCompactEndpoints W κ) :
    ∃ (F : C ⟶ locals W) (_ : Bicategory.Adjunction F (localIncl W)),
      W ⊆ localEquivalences (localObjects W) ∧
        invertedEdges F.hom = localEquivalences (localObjects W) ∧
          IsLocalization F.hom (localEquivalences (localObjects W)) := by
  obtain ⟨F, adj, -⟩ := hW.exists_adjunction_localIncl
  have : IsFullyFaithful (localIncl W).hom := inferInstanceAs (IsFullyFaithful (localObjects W).ι)
  have h : invertedEdges F.hom = localEquivalences (localObjects W) := by
    ext w
    refine ⟨fun hw x y e he z hz ↦ ?_, fun hw ↦ ?_⟩
    · subst he
      exact (adj.isEquivalence_map_iff_forall_precomp e).1
        ((e.mem_invertedEdges_iff F.hom).1 hw) ⟨z, hz⟩
    · exact ((Edge.mk' w).mem_invertedEdges_iff F.hom).2
        ((adj.isEquivalence_map_iff_forall_precomp _).2 fun d ↦ hw (Edge.mk' w) rfl _ d.property)
  exact ⟨F, adj, (le_localObjects_iff _ _).1 le_rfl, h,
    h ▸ adj.isLocalization_of_isFullyFaithful_right⟩

end SSet.HasCompactEndpoints

namespace SSet.QCat

/-- A left adjoint which inverts `W` inverts every local equivalence. -/
theorem localEquivalences_subset_invertedEdges_of_adjunction {C D : QCat.{u}} {F : C ⟶ D}
    {G : D ⟶ C} (adj : Bicategory.Adjunction F G) {W : Set (C.obj _⦋1⦌)}
    (h : W ⊆ invertedEdges F.hom) :
    localEquivalences (localObjects W) ⊆ invertedEdges F.hom := fun w hw ↦
  ((Edge.mk' w).mem_invertedEdges_iff F.hom).2
    ((adj.isEquivalence_map_iff_forall_precomp _).2 fun d ↦ hw (Edge.mk' w) rfl _
      ((mem_localObjects_obj_zero_iff _).2 ((adj.isLocalObject_right d).mono h)))

/-- A functor which preserves small colimits, from a presentable quasicategory to a locally small
one, inverts `W` exactly when it inverts every local equivalence. So the localization of `C` at the
local equivalences is universal among such functors inverting `W`. -/
theorem subset_invertedEdges_iff_localEquivalences_subset {C D : QCat.{max w u}}
    [IsPresentable.{w, u} C.obj] [IsLocallySmall.{w} D.obj] (F : C ⟶ D)
    [PreservesColimitsOfSize.{w, u} F.hom] {W : Set (C.obj _⦋1⦌)} :
    W ⊆ invertedEdges F.hom ↔ localEquivalences (localObjects W) ⊆ invertedEdges F.hom := by
  refine ⟨fun h ↦ ?_, ((le_localObjects_iff _ _).1 le_rfl).trans⟩
  obtain ⟨G, ⟨adj⟩⟩ := (exists_adjunction_iff_preservesColimitsOfSize F).2 inferInstance
  exact localEquivalences_subset_invertedEdges_of_adjunction adj h

end SSet.QCat

namespace SSet.IsPresentable

open QCat

variable {C : QCat.{max w u}} [IsPresentable.{w, u} C.obj] (W : Set (C.obj _⦋1⦌)) [Small.{w} W]

/-- For a small set `W` of edges of a presentable quasicategory `C`, there is a cardinal `μ` such
that `C` is `μ`-accessible and the endpoints of the edges in `W` are `μ`-compact. -/
theorem exists_hasCompactEndpoints : ∃ μ : Cardinal.{w},
    IsCardinalAccessible C.obj μ ∧ HasCompactEndpoints W μ := by
  obtain ⟨κ, -, hκ⟩ := exists_forall_isCardinalAccessible.{w, u} C.obj
  obtain ⟨μ, hμ, hμ', h⟩ := IsAccessible.exists_forall_isCardinalCompact.{w} C.obj
    (fun s : W × Bool ↦ if s.2 then C.obj.δ 1 s.1.val else C.obj.δ 0 s.1.val) κ
  exact ⟨μ, hκ μ hμ hμ', hasCompactEndpoints_iff.2 fun s hs ↦
    ⟨h (⟨s, hs⟩, true), h (⟨s, hs⟩, false)⟩⟩

/-- **The local objects are reflective**, for a small set `W` of edges of a presentable
quasicategory `C`: the inclusion of the full subcategory of `W`-local objects has a left adjoint,
which restricts to the identity. -/
theorem exists_adjunction_localIncl : ∃ (F : C ⟶ locals W)
    (_ : Bicategory.Adjunction F (localIncl W)), (localObjects W).ι ≫ F.hom = 𝟙 _ := by
  obtain ⟨μ, _, hW⟩ := exists_hasCompactEndpoints.{w, u} W
  exact hW.exists_adjunction_localIncl

/-- **Accessible localizations of presentable quasicategories are presentable.** For a small set `W`
of edges of a presentable quasicategory `C`, the full subcategory of `W`-local objects is
presentable. -/
theorem isPresentable_localObjects : IsPresentable.{w, u} (localObjects W : SSet) := by
  obtain ⟨μ, _, hW⟩ := exists_hasCompactEndpoints.{w, u} W
  exact hW.isPresentable_localObjects

/-- The inclusion of the objects local for a small set of edges of a presentable quasicategory is
accessible. -/
theorem isAccessibleFunctor_localObjects_ι : IsAccessibleFunctor.{w} (localObjects W).ι := by
  obtain ⟨μ, _, hW⟩ := exists_hasCompactEndpoints.{w, u} W
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C.obj) (κ := μ)
  exact hW.isAccessibleFunctor

/-- **The universal property of accessible localizations.** For a small set `W` of edges of a
presentable quasicategory `C`, the reflector onto the `W`-local objects is the localization of `C`
at the local equivalences, that is at the edges which every `W`-local object sees as equivalences.
These include the edges in `W`. -/
theorem exists_isLocalization_localEquivalences :
    ∃ (F : C ⟶ locals W) (_ : Bicategory.Adjunction F (localIncl W)),
      W ⊆ localEquivalences (localObjects W) ∧
        invertedEdges F.hom = localEquivalences (localObjects W) ∧
          IsLocalization F.hom (localEquivalences (localObjects W)) := by
  obtain ⟨μ, _, hW⟩ := exists_hasCompactEndpoints.{w, u} W
  exact hW.exists_isLocalization_localEquivalences

end SSet.IsPresentable
