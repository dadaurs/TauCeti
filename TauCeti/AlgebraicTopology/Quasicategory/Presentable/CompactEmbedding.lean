/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Comma.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.ColimitGeneration
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Envelope
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit

/-!
# Embeddings of quasicategories with enough compact colimits

Let `X` be a locally small quasicategory and `P` a class of objects of `X`. We call a colimit
cocone in `X` *`P`-compact* if the functors `Hom_X(y, -)` with `y` in `P` take it to a colimit
cocone of spaces. Suppose that the full subcategory on `P` is essentially small and that every
object of `X` is the vertex of a `P`-compact colimit cocone of a small `κ`-filtered diagram in `P`.

We show that `X` has a fully faithful functor to a `κ`-accessible quasicategory `E` with small
colimits which sends the objects in `P` to `κ`-compact objects, and which preserves the `P`-compact
colimits as well as the `κ`-small colimits in `P` (`SSet.QCat.exists_compactEmbedding`). We do not
assume that `X` has `κ`-filtered colimits. The basic example for `X` is the total space of a
coCartesian fibration with `κ`-accessible fibres over the nerve of a small category.

The functor is the left Kan extension of the presentable envelope of the full subcategory on `P`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.3.5.11.
-/

public section

open CategoryTheory Opposite Simplicial

universe w u

namespace SSet

variable {X K : SSet.{u}}

/-- A colimit cocone `a` is *compact* for a class `P` of vertices if the maps out of the vertices in
`P` take it to a colimit cocone of spaces: the inclusion of `K ×_X X_{y/}` in
`(K ⋆ Δ[0]) ×_X X_{y/}` is a weak homotopy equivalence for `y` in `P`. -/
structure IsCompactColimit (P : X _⦋0⦌ → Prop) {p : K ⟶ X} (a : (coslice p) _⦋0⦌) : Prop where
  isColimit : coslice.IsColimit p a
  isWeakHomotopyEquivalence_map (y : X _⦋0⦌) (hy : P y) : IsWeakHomotopyEquivalence
    (comma.map (b := y) (join.inl K Δ[0]) (coslice.objEquiv a).property)

namespace IsCompactColimit

variable [Quasicategory X] {P : X _⦋0⦌ → Prop}

omit [Quasicategory X] in
private lemma inr_eq {p : K ⟶ X} (a : (coslice p) _⦋0⦌) :
    join.inr _ _ ≫ (coslice.objEquiv a).val = const ((coslice.π _).app _ a) := by
  rw [coslice.π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The map to `X_P ×_X X_{/x}` given by a `P`-compact colimit cocone in `P` is final. -/
private lemma isFinal_lift (p : K ⟶ X.fullEnhancedSubcategory P)
    {a : (coslice (p ≫ (X.fullEnhancedSubcategory P).ι)) _⦋0⦌} (ha : IsCompactColimit P a)
    {x : X _⦋0⦌} (hx : join.inr _ _ ≫ (coslice.objEquiv a).val = const x) :
    IsFinal (leftComma.lift p (coslice.objEquiv a).val hx (coslice.objEquiv a).property) := by
  refine (leftComma.isFinal_iff_of_fullEnhancedSubcategory _).2 fun y hy ↦ ?_
  rw [leftComma.lift_toSlice]
  exact isWeaklyContractible_comma_homEquiv_symm_of_isWeakHomotopyEquivalence hx y
    (ha.isWeakHomotopyEquivalence_map _ hy)

/-- Left Kan extensions from `P` preserve `P`-compact colimits. -/
private lemma isColimit_map {D : SSet.{u}} [Quasicategory D] {G : X ⟶ D}
    (hG : ∀ x, coslice.IsColimit _
      (leftComma.pointwiseCocone (X.fullEnhancedSubcategory P).ι x G))
    {p : K ⟶ X} {a : (coslice p) _⦋0⦌} (ha : IsCompactColimit P a)
    (hp : ∃ c, coslice.IsColimit (p ≫ G) c) : coslice.IsColimit (p ≫ G)
      ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ a) := by
  have hi (n : ℕ) : HasLiftingProperty ∂Δ[n + 1].ι (X.fullEnhancedSubcategory P).ι :=
    hasLiftingProperty_fullEnhancedSubcategory_ι _ _ fun y ↦
      ⟨⟨y, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩
  refine coslice.isColimit_map_of_isLeftKanExtension _ hi hG (inr_eq a) ?_ hp
  rintro y ⟨z, hz⟩
  exact isWeaklyContractible_comma_homEquiv_symm_of_isWeakHomotopyEquivalence _ y
    (ha.isWeakHomotopyEquivalence_map _
      (hz ▸ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 z.property))

/-- Let `G` be a functor, `y` a vertex and `a` a colimit cocone such that `Hom(y, -)` preserves `a`
and `Hom(G y, -)` preserves its image. If `G` is fully faithful on the maps from `y` to the
diagram, then it is so on the maps from `y` to the colimit. -/
private lemma isWeakHomotopyEquivalence_map_apex {D : SSet.{u}} [Quasicategory D] (G : X ⟶ D)
    {p : K ⟶ X} {a : (coslice p) _⦋0⦌} (y : X _⦋0⦌)
    (h₁ : IsWeakHomotopyEquivalence
      (comma.map (b := y) (join.inl K Δ[0]) (coslice.objEquiv a).property))
    (h₂ : IsWeakHomotopyEquivalence (comma.map (b := G.app _ y) (join.inl K Δ[0])
      (coslice.objEquiv ((coslice.map (𝟙 K) G (Category.id_comp (p ≫ G))).app _ a)).property))
    (h : ∀ k, IsWeakHomotopyEquivalence (rightMappingSpace.map y (p.app _ k) G)) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map y ((coslice.π p).app _ a) G) := by
  have hn {L L' Z W : SSet.{u}} {q : L ⟶ Z} {q' : L' ⟶ Z} (b : L' ⟶ L) (hb : b ≫ q = q')
      (j : Z ⟶ W) (z : Z _⦋0⦌) : comma.map b hb ≫ comma.postcomp q j z =
        comma.postcomp q' j z ≫ comma.map b (by rw [← Category.assoc, hb]) := by
    apply (comma.isPullback _ _).hom_ext <;> simp
  have hq : (coslice.objEquiv ((coslice.map (𝟙 K) G (Category.id_comp (p ≫ G))).app _ a)).val =
      (coslice.objEquiv a).val ≫ G := by
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
  have h₂' := comma.isWeakHomotopyEquivalence_map_of_eq _
    (by rw [← Category.assoc, (coslice.objEquiv a).property]) hq h₂
  have h₃ := comma.isWeakHomotopyEquivalence_postcomp p G y h
  -- The comparison over the whole cocone.
  have h₄ : IsWeakHomotopyEquivalence (comma.postcomp (coslice.objEquiv a).val G y) := by
    have := hn _ (coslice.objEquiv a).property G y
    have : IsWeakHomotopyEquivalence (comma.map (b := y) (join.inl K Δ[0])
        (coslice.objEquiv a).property ≫ comma.postcomp (coslice.objEquiv a).val G y) := by
      rw [this]
      infer_instance
    exact .of_precomp (comma.map (b := y) (join.inl K Δ[0]) (coslice.objEquiv a).property) _
  -- Restrict to the fibres over the cone point.
  let v : (join K Δ[0]) _⦋0⦌ := yonedaEquiv (join.inr K Δ[0])
  have hv : (coslice.objEquiv a).val.app _ v = (coslice.π p).app _ a := by
    rw [coslice.π_app, yonedaEquiv_comp]
  have ht {Z : SSet.{u}} [Z.Quasicategory] (q : join K Δ[0] ⟶ Z) (z : Z _⦋0⦌) :
      IsWeakHomotopyEquivalence (leftMappingSpace.toComma q z (a := v) rfl) :=
    (rightAnodyneExtensions_le_anodyneExtensions _
      (leftMappingSpace.rightAnodyneExtensions_toComma _ _ _ (by
        rw [← eq_const_yonedaEquiv]
        exact join.rightAnodyneExtensions_inr K))).isWeakHomotopyEquivalence
  have := ht (coslice.objEquiv a).val y
  have := ht ((coslice.objEquiv a).val ≫ G) (G.app _ y)
  have h₅ := comma.toComma_postcomp (coslice.objEquiv a).val G y v
  have h₆ : IsWeakHomotopyEquivalence (leftMappingSpace.map y
      ((coslice.objEquiv a).val.app _ v) G ≫
        leftMappingSpace.toComma ((coslice.objEquiv a).val ≫ G) (G.app _ y) (a := v) rfl) := by
    rw [← h₅]
    infer_instance
  rw [← hv]
  exact leftMappingSpace.isWeakHomotopyEquivalence_map_iff.1 (.of_postcomp _
    (leftMappingSpace.toComma ((coslice.objEquiv a).val ≫ G) (G.app _ y) (a := v) rfl))

end IsCompactColimit

namespace QCat

variable {κ : Cardinal.{w}}

/-- **Extension of an embedding of the compact objects.** Let `P` be a class of vertices of `X` such
that every vertex of `X` is a `P`-compact colimit of a small `κ`-filtered diagram in `P`. Let `i` be
a fully faithful functor with `κ`-compact values from the full subcategory on `P` to a
quasicategory with small colimits. Then `i` extends to a fully faithful functor on `X` which
preserves small `P`-compact colimits. -/
theorem exists_extension_of_isCompactColimit {X E : QCat.{max w u}}
    [HasColimitsOfSize.{w, u} E.obj] {P : X.obj _⦋0⦌ → Prop}
    (i : (⟨X.obj.fullEnhancedSubcategory P, inferInstance⟩ : QCat) ⟶ E)
    (hi : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b i.hom))
    (hc : ∀ a, IsCardinalCompact (i.hom.app _ a) κ)
    (H : ∀ x : X.obj _⦋0⦌, ∃ (K : SSet.{max w u}) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌))
      (_ : K.IsCardinalFiltered κ) (p : K ⟶ X.obj) (a : (coslice p) _⦋0⦌),
        (∀ k, P (p.app _ k)) ∧ IsCompactColimit P a ∧ (coslice.π p).app _ a = x) :
    ∃ G : X ⟶ E, (X.obj.fullEnhancedSubcategory P).ι ≫ G.hom = i.hom ∧
      (∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b G.hom)) ∧
      ∀ ⦃K : SSet.{max w u}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)] ⦃p : K ⟶ X.obj⦄
        ⦃a : (coslice p) _⦋0⦌⦄, IsCompactColimit P a → coslice.IsColimit (p ≫ G.hom)
          ((coslice.map (𝟙 K) G.hom (Category.id_comp _)).app _ a) := by
  let S := X.obj.fullEnhancedSubcategory P
  have H' (x : X.obj _⦋0⦌) : ∃ (K : SSet.{max w u}) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌))
      (_ : K.IsCardinalFiltered κ) (p : K ⟶ S) (a : (coslice (p ≫ S.ι)) _⦋0⦌),
        IsCompactColimit P a ∧ (coslice.π _).app _ a = x := by
    obtain ⟨K, h₁, h₂, p, a, hp, ha, hx⟩ := H x
    obtain ⟨p, rfl⟩ : ∃ p' : K ⟶ S, p' ≫ S.ι = p :=
      ⟨Subcomplex.lift p ((range_le_fullEnhancedSubcategory_iff _ _).2 hp), Subcomplex.lift_ι _ _⟩
    exact ⟨K, h₁, h₂, p, a, ha, hx⟩
  -- The pointwise left Kan extension exists.
  have hF : (ihomObj₀Equiv (S : SSet) E.obj).symm i.hom ∈
      (leftKanExtendable E.obj S.ι).obj _ := mem_leftKanExtendable_iff.2 fun x ↦ by
    obtain ⟨K, _, _, p, a, ha, rfl⟩ := H' x
    exact (coslice.exists_isColimit_iff_of_isFinal
      (IsCompactColimit.isFinal_lift p ha (IsCompactColimit.inr_eq a))
      (p := leftComma.π _ _ ≫ i.hom) rfl).1 (HasColimitsOfSize.exists_isColimit_of_small.{w, u} _)
  obtain ⟨G', hG'⟩ := exists_app_eq_of_rlp
    (leftKanExtensions.rlp_restriction E.obj P) ⟨_, hF⟩
  obtain ⟨G, hG⟩ : ∃ G : X.obj ⟶ E.obj, (ihomObj₀Equiv _ _).symm G = G'.val :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hGi : S.ι ≫ G = i.hom := by
    apply (ihomObj₀Equiv _ _).symm.injective
    have h := congr(($(leftKanExtensions.restriction_ι E.obj S.ι)).app _ G')
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hG'] at h
    rw [← pre_app_app_ihomObj₀Equiv_symm, hG]
    exact h.symm
  have hG'' : ∀ x, coslice.IsColimit _ (leftComma.pointwiseCocone S.ι x G) :=
    mem_leftKanExtensions_iff.1 (hG ▸ G'.property)
  have hpres ⦃K : SSet.{max w u}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)] ⦃p : K ⟶ X.obj⦄
      ⦃a : (coslice p) _⦋0⦌⦄ (ha : IsCompactColimit P a) : coslice.IsColimit (p ≫ G)
        ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ a) :=
    ha.isColimit_map hG'' (HasColimitsOfSize.exists_isColimit_of_small.{w, u} _)
  -- Full faithfulness within `P`.
  have hPP (a b : X.obj _⦋0⦌) (ha : P a) (hb : P b) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map a b G) := by
    let a' : (S : SSet) _⦋0⦌ := ⟨a, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 ha⟩
    let b' : (S : SSet) _⦋0⦌ := ⟨b, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hb⟩
    have h := hi a' b'
    rw [← hGi, rightMappingSpace.map_comp] at h
    have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι P a' b'
    exact @IsWeakHomotopyEquivalence.of_precomp _ _ _ (rightMappingSpace.map a' b' S.ι)
      (rightMappingSpace.map a b G) inferInstance h
  -- Full faithfulness on the maps out of `P`.
  have hP (y x : X.obj _⦋0⦌) (hy : P y) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map y x G) := by
    obtain ⟨K, _, _, p, a, hp, ha, rfl⟩ := H x
    have hy' : IsCardinalCompact (G.app _ y) κ := by
      have := hc ⟨y, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hy⟩
      rwa [← hGi] at this
    exact IsCompactColimit.isWeakHomotopyEquivalence_map_apex G y
      (ha.isWeakHomotopyEquivalence_map y hy)
      (hy'.isWeakHomotopyEquivalence_map (hpres ha)) fun k ↦ hPP _ _ hy (hp k)
  refine ⟨ObjectProperty.homMk G, hGi,
    isWeakHomotopyEquivalence_map_of_exists_isColimitCocone _ fun x ↦ ?_, hpres⟩
  obtain ⟨K, _, _, p, a, hp, ha, rfl⟩ := H x
  refine ⟨K, (coslice.objEquiv a).val, (isColimitCocone_iff _).2 ha.isColimit,
    (isColimitCocone_comp_iff a G _).2 (hpres ha), (coslice.π_app _).symm, fun k x' ↦ ?_⟩
  rw [(coslice.objEquiv a).property]
  exact hP _ _ (hp k)

/-- **Embeddings of quasicategories with enough compact colimits.** Let `X` be a locally small
quasicategory and `P` a class of vertices of `X`, such that the full subcategory on `P` is
essentially small, and every vertex of `X` is a `P`-compact colimit of a small `κ`-filtered diagram
in `P`. Then there is a fully faithful functor `G` from `X` to a `κ`-accessible quasicategory with
small colimits, such that `G` sends `P` to `κ`-compact objects, and preserves small `P`-compact
colimits and the `κ`-small colimits in the full subcategory on `P`. -/
theorem exists_compactEmbedding (hκ : κ.IsRegular) {X : QCat.{w + 1}} [IsLocallySmall.{w} X.obj]
    {P : X.obj _⦋0⦌ → Prop}
    [EssentiallySmall.{w} (X.obj.fullEnhancedSubcategory P : SSet).HomotopyCategory]
    (H : ∀ x : X.obj _⦋0⦌, ∃ (K : SSet.{w + 1}) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌))
      (_ : K.IsCardinalFiltered κ) (p : K ⟶ X.obj) (a : (coslice p) _⦋0⦌),
        (∀ k, P (p.app _ k)) ∧ IsCompactColimit P a ∧ (coslice.π p).app _ a = x) :
    ∃ (E : QCat.{w + 1}) (G : X ⟶ E), IsCardinalAccessible E.obj κ ∧
      HasColimitsOfSize.{w, w + 1} E.obj ∧ (∀ x, P x → IsCardinalCompact (G.hom.app _ x) κ) ∧
      (∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b G.hom)) ∧
      PreservesCardinalSmallColimits ((X.obj.fullEnhancedSubcategory P).ι ≫ G.hom) κ ∧
      ∀ ⦃K : SSet.{w + 1}⦄ [Small.{w} (Σ n : ℕ, K _⦋n⦌)] ⦃p : K ⟶ X.obj⦄
        ⦃a : (coslice p) _⦋0⦌⦄, IsCompactColimit P a → coslice.IsColimit (p ≫ G.hom)
          ((coslice.map (𝟙 K) G.hom (Category.id_comp _)).app _ a) := by
  have : IsLocallySmall.{w} (X.obj.fullEnhancedSubcategory P : SSet) :=
    isLocallySmall_fullEnhancedSubcategory X.obj P
  obtain ⟨E, i, h₁, h₂, h₃, h₄, h₅⟩ := exists_presentableEnvelope hκ
    ⟨X.obj.fullEnhancedSubcategory P, inferInstance⟩
  obtain ⟨G, hG, hG', hG''⟩ := exists_extension_of_isCompactColimit i h₅ h₃ H
  refine ⟨E, G, h₁, h₂, fun x hx ↦ ?_, hG', hG ▸ h₄, hG''⟩
  have := h₃ ⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hx⟩
  rwa [← hG] at this

end QCat

end SSet
