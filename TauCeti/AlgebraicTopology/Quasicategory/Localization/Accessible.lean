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
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.NaturalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Localization.SmallReflection
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
import TauCeti.AlgebraicTopology.SimplicialSet.Shrink
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily

/-!
# Accessible localizations of presentable quasicategories

Let `C` be a `κ`-accessible quasicategory with small colimits, and let `W` be a class of edges of
`C` between `κ`-compact objects. We show that the full subcategory of `W`-local objects is
reflective and presentable, and that its reflector is the localization of `C` at the edges which
the local objects see as equivalences. This is the form of HTT, Proposition 5.5.4.15, in which the
accessibility of `C` and the compactness of the endpoints of `W` are bounded by the same cardinal.

The proof replaces the `κ`-compact objects by a small quasicategory `L`. Every object of `C` is the
colimit of a small diagram in `L`, every edge in `W` is equivalent to the image of an edge of `L`,
and diagrams in `L` with fewer than `κ` nondegenerate simplices have colimits, which `L ⟶ C`
preserves. So the reflections exist by `SSet.exists_isInitialVertex_comma_localObjects_of_small`.
The class `W` itself is not assumed to be small.

## Main results

* `SSet.HasCompactEndpoints.exists_adjunction_localIncl`: the inclusion of the local objects has a
  left adjoint which restricts to the identity on them.
* `SSet.HasCompactEndpoints.isPresentable_localObjects`: the local objects form a presentable
  quasicategory.
* `SSet.HasCompactEndpoints.exists_isLocalization_localEquivalences`: the reflector is the
  localization of `C` at the local equivalences.
* `SSet.QCat.subset_invertedEdges_iff_localEquivalences_subset`: a functor preserving small
  colimits inverts `W` exactly when it inverts the local equivalences (HTT 5.5.4.20).

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.5.4.2, 5.5.4.15 and 5.5.4.20.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet

open HomotopyCategory QCat

variable {C : SSet.{max w u}} [C.Quasicategory] {κ : Cardinal.{w}}

/-- A diagram of compact objects with fewer than `κ` nondegenerate simplices has a colimit, whose
vertex is compact. -/
private lemma exists_isColimit_isCardinalCompact [IsCardinalAccessible C κ]
    [HasColimitsOfSize.{w, u} C] {Y : SSet.{max w u}} (hY : HasCardinalLT Y.N κ)
    (p : Y ⟶ C) (hp : ∀ y, IsCardinalCompact (p.app _ y) κ) :
    ∃ c, coslice.IsColimit p c ∧
      IsCardinalCompact ((coslice.π _).app _ c) κ := by
  have : Fact κ.IsRegular := ⟨IsCardinalAccessible.isRegular C⟩
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C) (κ := κ)
  have : Small.{w} (Σ n : ℕ, Y _⦋n⦌) := by
    obtain ⟨ι, Z, hZ⟩ := exists_small_family_of_hasCardinalLT.{w, u} κ
    obtain ⟨i, ⟨e⟩⟩ := hZ Y hY
    refine small_of_injective (f := fun x ↦ (⟨x.1, (e.inv.app _ x.2).down⟩ : Σ n : ℕ, Z i _⦋n⦌)) ?_
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    refine Sigma.ext rfl (heq_of_eq ?_)
    have h' := congrArg (e.hom.app _) (ULift.ext (eq_of_heq h))
    rwa [Iso.inv_hom_id_app_apply, Iso.inv_hom_id_app_apply] at h'
  obtain ⟨c, hc⟩ := HasColimitsOfSize.exists_isColimit_of_small.{w, u} p
  exact ⟨c, hc, .of_isColimit hY hp hc⟩

/-- An equivalence creates colimits. -/
private lemma exists_isColimit_of_isCategoricalEquivalence {U K : QCat.{u}} {F : U ⟶ K}
    (hF : IsCategoricalEquivalence F) {Y : SSet.{u}} (g : Y ⟶ U.obj)
    (h : ∃ c, coslice.IsColimit (g ≫ F.hom) c) :
    ∃ d, coslice.IsColimit g d ∧
      coslice.IsColimit (g ≫ F.hom) ((coslice.map (𝟙 Y) F.hom (Category.id_comp _)).app _ d) := by
  obtain ⟨G, _, ⟨a⟩, ⟨b⟩⟩ := hF.exists_mutual_adjunction
  have := hF.isFullyFaithful
  obtain ⟨d, hd⟩ := b.exists_isColimit_of_isFullyFaithful_right g h
  exact ⟨d, hd, a.leftAdjoint_isColimit_map hd⟩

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
  let P : C _⦋0⦌ → Prop := (IsCardinalCompact · κ)
  have key (S : C.Subcomplex) [Quasicategory (S : SSet)] (h : C.compactObjects κ = S) :
      ∃ (L : SSet.{w}) (_ : Quasicategory L) (f : uliftFunctor.{u}.obj L ⟶ (S : SSet)),
        IsCategoricalEquivalence (X := ⟨uliftFunctor.{u}.obj L, inferInstance⟩)
          (Y := ⟨S, inferInstance⟩) (ObjectProperty.homMk f) := by
    subst h
    exact IsCardinalAccessible.exists_isCategoricalEquivalence_compactObjects.{w, u} C κ
  obtain ⟨L, hL, f, hf⟩ := key (C.fullEnhancedSubcategory P) (compactObjects_eq C κ)
  have hj (a b) : IsWeakHomotopyEquivalence
      (rightMappingSpace.map a b (f ≫ (C.fullEnhancedSubcategory P).ι)) := by
    have h₁ : IsWeakHomotopyEquivalence (rightMappingSpace.map a b f) :=
      hf.isWeakHomotopyEquivalence_rightMappingSpace_map a b
    rw [rightMappingSpace.map_comp]
    infer_instance
  have : IsFullyFaithful f := hf.isFullyFaithful
  refine ⟨L, hL, f ≫ (C.fullEnhancedSubcategory P).ι, hj,
    fun a ↦ (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (f.app _ a).property, fun Y hY g ↦ ?_,
    fun x ↦ ?_, fun x y e hx hy ↦ ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_isColimit_isCardinalCompact hY
      ((g ≫ f) ≫ (C.fullEnhancedSubcategory P).ι)
      fun y ↦ (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (f.app _ (g.app _ y)).property
    obtain ⟨c₀, hc₀, -⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq
      P (g ≫ f) c hc hc'
    obtain ⟨d, -, hd⟩ := exists_isColimit_of_isCategoricalEquivalence hf g ⟨c₀, hc₀⟩
    have hd' := (coslice.isColimit_map_fullEnhancedSubcategory_ι_iff
      P (g ≫ f) c hc hc' _).2 hd
    obtain ⟨⟨b, rfl⟩, rfl⟩ := coslice.objEquiv.symm.surjective d
    refine ⟨b, rfl, ?_⟩
    refine cast (congrArg (coslice.IsColimit _) (coslice.objEquiv.injective ?_)) hd'
    ext1
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, join.map_id, Category.id_comp, Category.id_comp]
    rfl
  · obtain ⟨S, -, hS, hg⟩ := IsCardinalAccessible.exists_generators (C := C) (κ := κ)
    obtain ⟨A, _, _, p, hp, c, hc, ⟨i⟩⟩ := (generatesUnderCardinalFilteredColimits_iff S κ).1 hg x
    obtain ⟨A₀, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} A
    obtain ⟨G, hG, ⟨a⟩, -⟩ := hf.exists_mutual_adjunction
    have := hG.isFullyFaithful
    obtain ⟨H, hH⟩ := a.exists_homotopy_counit_of_isFullyFaithful
    let p₀ : A ⟶ (C.fullEnhancedSubcategory P : SSet) :=
      Subcomplex.lift p ((range_le_fullEnhancedSubcategory_iff _ p).2 fun k ↦ hS _ (hp k))
    let H' := (H.precomp (e.hom ≫ p₀)).postcomp (C.fullEnhancedSubcategory P).ι
    have hH' (k) : (H'.component k).IsEquivalence := by
      rw [Homotopy.component_postcomp, Homotopy.component_precomp]
      exact (hH _).map _
    have hc' := (coslice.isColimit_map_iff_of_isIso e.hom (𝟙 C)
      (q := (e.hom ≫ p₀) ≫ 𝟙 _ ≫ (C.fullEnhancedSubcategory P).ι) rfl c).2 hc
    have hc₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (coslice.map_π e.hom (𝟙 C)
        (q := (e.hom ≫ p₀) ≫ 𝟙 _ ≫ (C.fullEnhancedSubcategory P).ι) rfl) _) c
    obtain ⟨d, hd, hd'⟩ := (coslice.exists_isColimit_π_app_eq_iff_of_pointwiseEquivalence
      H' hH' _).2 ⟨_, hc', hc₁⟩
    obtain ⟨d', hd₁, hd₂⟩ := hd.exists_π_app_eq (eqToIso (congrArg mk hd') ≪≫ i.symm)
    refine ⟨A₀, uliftFunctor.{u}.preimage (e.hom ≫ p₀ ≫ G.hom), ?_⟩
    rw [Functor.map_preimage]
    exact ⟨d', hd₁, hd₂⟩
  · have hs (x : C _⦋0⦌) (hx : IsCardinalCompact x κ) :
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
