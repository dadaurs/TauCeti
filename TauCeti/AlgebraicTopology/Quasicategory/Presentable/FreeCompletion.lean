/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Presentation
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpaceULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexDetection
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.UniversalProperty

/-!
# The free completion under `κ`-small colimits is fully faithful

Let `κ` be an uncountable regular cardinal and `X` a small quasicategory. The free completion
`k : X ⟶ B` of `X` under `κ`-small colimits is fully faithful
(`SSet.isWeakHomotopyEquivalence_map_of_isColimitPresentation`).

For the proof we compare `B` with the presheaves of spaces on `X`. The Yoneda embedding extends to
`l : B ⟶ P(X)`. The quasicategory `B` embeds in `D = Ind_κ(B)`, and the composite `X ⟶ B ⟶ D`
extends to `r : P(X) ⟶ D`. The composites `X ⟶ B ⟶ P(X)` and `B ⟶ P(X) ⟶ D` are both fully
faithful, and so `k` is fully faithful by the two out of six property.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.3.6.2.
-/

public section

open CategoryTheory MonoidalClosed Simplicial SSet.QCat

universe w u

namespace SSet

/-- The two out of six property for functors that induce weak homotopy equivalences of mapping
spaces. -/
private lemma isWeakHomotopyEquivalence_map_of_comp_of_comp {A B C D : SSet.{u}} [Quasicategory A]
    [Quasicategory B] [Quasicategory C] [Quasicategory D] (k : A ⟶ B) (l : B ⟶ C) (r : C ⟶ D)
    (h₁ : ∀ x y, IsWeakHomotopyEquivalence (rightMappingSpace.map x y (k ≫ l)))
    (h₂ : ∀ x y, IsWeakHomotopyEquivalence (rightMappingSpace.map x y (l ≫ r))) (x y : A _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y k) := by
  have h₁ := (rightMappingSpace.isIso_mapClass_iff x y (k ≫ l)).2 (h₁ x y)
  have h₂ := (rightMappingSpace.isIso_mapClass_iff _ _ (l ≫ r)).2 (h₂ (k.app _ x) (k.app _ y))
  rw [← rightMappingSpace.isIso_mapClass_iff]
  rw [rightMappingSpace.mapClass_comp] at h₁ h₂
  have : IsSplitEpi (rightMappingSpace.mapClass (k.app _ x) (k.app _ y) l) :=
    ⟨⟨⟨inv (_ ≫ _) ≫ rightMappingSpace.mapClass x y k, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
  have : IsSplitMono (rightMappingSpace.mapClass (k.app _ x) (k.app _ y) l) :=
    ⟨⟨⟨rightMappingSpace.mapClass _ _ r ≫ inv (_ ≫ _), by
      rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩
  have := isIso_of_mono_of_isSplitEpi (rightMappingSpace.mapClass (k.app _ x) (k.app _ y) l)
  exact IsIso.of_isIso_comp_right _ (rightMappingSpace.mapClass (k.app _ x) (k.app _ y) l)

/-- Equivalent functors induce weak homotopy equivalences of mapping spaces together. -/
lemma EquivalentFunctors.isWeakHomotopyEquivalence_map_iff {X Y : SSet.{u}} [Quasicategory Y]
    {f g : X ⟶ Y} (h : EquivalentFunctors f g) (x y : X _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y f) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y g) := by
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h
  have := rightMappingSpace.isWeakHomotopyEquivalence_map_iff_of_isEquivalence he x y
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- Colimit preserving functors on a presented quasicategory are equivalent if their restrictions to
the generators are. -/
private lemma equivalentFunctors_of_comp {ι : Type*} {K : ι → SSet.{u}}
    {A B Y : SSet.{u}} [hA : Quasicategory A] [Quasicategory Y]
    {R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop} {k : A ⟶ B}
    (hk : IsColimitPresentation K R k) (hY : HasColimitsOfShapes K Y) {f g : B ⟶ Y}
    (hf : PreservesColimitsOfShapes K f) (hg : PreservesColimitsOfShapes K g)
    (h : EquivalentFunctors (k ≫ f) (k ≫ g)) : EquivalentFunctors f g := by
  have := hk.quasicategory
  let S : ColimitSketch K := ⟨A, R⟩
  let P : ObjectProperty QCat.{u} := fun D ↦ HasColimitsOfShapes K D.obj
  have hS : IsColimitPresentation K S.rel k := hk
  have hu := hS.isLocalEquivalence.isUniversal hk.hasColimitsOfShapes (P := P) fun _ h ↦ h
  obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1 h
  obtain ⟨i⟩ := hu.nonempty_iso (X := S) (hX := hA) (B := ⟨B, inferInstance⟩)
    (m := ObjectProperty.homMk k) (D := ⟨Y, inferInstance⟩) hY
    (f := ObjectProperty.homMk f) (g := ObjectProperty.homMk g) hf hg
    (QCat.nonempty_iso_of_isEquivalence ha)
  exact EquivalentFunctors.iff_exists_edge.2 (QCat.exists_isEquivalence_of_iso i)

variable {κ : Cardinal.{w}}

/-- The free completion is fully faithful, in the larger universe. -/
private lemma isWeakHomotopyEquivalence_map_uliftFunctor (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ)
    {ι : Type w} {K : ι → SSet.{w + 1}} (hK : IsCardinalShapeFamily κ K) {X B : SSet.{w}}
    [Quasicategory X] {k : X ⟶ B}
    (hk : IsColimitPresentation K (fun _ _ ↦ False) (uliftFunctor.{w + 1}.map k)) (x y) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y (uliftFunctor.{w + 1}.map k)) := by
  let X' : SSet.{w + 1} := uliftFunctor.{w + 1}.obj X
  let B' : SSet.{w + 1} := uliftFunctor.{w + 1}.obj B
  let k' : X' ⟶ B' := uliftFunctor.{w + 1}.map k
  change IsWeakHomotopyEquivalence (rightMappingSpace.map x y k')
  have : Quasicategory B' := hk.quasicategory
  have : B'.HasCardinalSmallColimits κ := (hK.hasColimitsOfShapes_iff _).1 hk.hasColimitsOfShapes
  have : Small.{w} (Σ n : ℕ, X' _⦋n⦌) := small_sigma_uliftFunctor.{w, w, w + 1} X
  have hB : IsRexObject κ (⟨B', inferInstance⟩ : QCat.{w + 1}) := isRexObject_uliftFunctor hκ' B
  obtain ⟨D, ⟨_, _⟩, f, hf⟩ := hB.exists_isCategoricalEquivalence_compactPart hκ
  -- The embedding of `B` in `D = Ind_κ(B)`.
  let i : B' ⟶ D.obj := f.hom ≫ (compactPartι D κ).hom
  have : PreservesCardinalSmallColimits (compactPartι D κ).hom κ :=
    inferInstanceAs (PreservesCardinalSmallColimits (D.obj.compactObjects κ).ι κ)
  have : PreservesCardinalSmallColimits f.hom κ := hf.preservesCardinalSmallColimits
  have hi : PreservesCardinalSmallColimits i κ := inferInstance
  have hi' (a b) : IsWeakHomotopyEquivalence (rightMappingSpace.map a b i) := by
    have := ((isCategoricalEquivalence_iff f).1 hf).1 a b
    have h (S : D.obj.Subcomplex) (P) (hS : S = D.obj.fullEnhancedSubcategory P) (a b) :
        IsWeakHomotopyEquivalence (rightMappingSpace.map a b S.ι) := by
      subst hS
      have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι P a b
      infer_instance
    have : IsWeakHomotopyEquivalence
        (rightMappingSpace.map (f.hom.app _ a) (f.hom.app _ b) (compactPartι D κ).hom) :=
      h _ _ (compactObjects_eq _ κ) _ _
    rw [rightMappingSpace.map_comp]
    infer_instance
  have hD := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} D.obj κ
  have hP := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} (presheaves X') κ
  -- The Yoneda embedding extends to `B`.
  obtain ⟨l, hl, hl'⟩ := hk.exists_comp_eq ((hK.hasColimitsOfShapes_iff _).2 hP)
    (yonedaEmbedding X') fun _ _ h ↦ h.elim
  -- The functor from `X` to `D` extends to presheaves.
  obtain ⟨r, hr, ⟨j⟩⟩ := (yonedaEmbedding.isUniversal X'
    (Q := fun D ↦ HasColimitsOfSize.{w, w + 1} D.obj) fun _ h ↦ h).exists_nonempty_iso
    (X := .discrete smallShape.{w, w + 1} X') (hX := inferInstanceAs (Quasicategory X'))
    (B := ⟨presheaves X', inferInstance⟩)
    (m := ObjectProperty.homMk (yonedaEmbedding X')) (D := D) ‹_›
    (ObjectProperty.homMk (k' ≫ i)) fun _ _ h ↦ h.elim
  have := (preservesColimitsOfShapes_smallShape_iff _).1 hr
  have hlr : EquivalentFunctors (l ≫ r.hom) i := by
    refine equivalentFunctors_of_comp hk ((hK.hasColimitsOfShapes_iff _).2 hD)
      (hl'.comp ((hK.preservesColimitsOfShapes_iff _).2 inferInstance))
      ((hK.preservesColimitsOfShapes_iff _).2 hi) ?_
    refine .trans (.of_eq (by rw [← Category.assoc, hl])) ?_
    exact EquivalentFunctors.iff_exists_edge.2 (QCat.exists_isEquivalence_of_iso j)
  refine isWeakHomotopyEquivalence_map_of_comp_of_comp k' l r.hom (fun a b ↦ ?_) (fun a b ↦
    (hlr.isWeakHomotopyEquivalence_map_iff a b).2 (hi' a b)) x y
  rw [hl]
  exact yonedaEmbedding.isWeakHomotopyEquivalence_map a b

@[reassoc]
private lemma uliftCocone_comp {K C D : SSet.{w}} (φ : join K Δ[0] ⟶ C) (m : C ⟶ D) :
    uliftCocone.{u} (φ ≫ m) = uliftCocone.{u} φ ≫ uliftFunctor.{u}.map m := by
  rw [← joinPointUliftIso_hom_comp, ← joinPointUliftIso_hom_comp, Functor.map_comp,
    Category.assoc]

/-- The universe lift of a simplicial set with `κ`-small colimits has `κ`-small colimits. -/
lemma hasCardinalSmallColimits_uliftFunctor_obj (B : SSet.{w}) [B.HasCardinalSmallColimits κ] :
    (uliftFunctor.{u}.obj B).HasCardinalSmallColimits κ where
  exists_isColimit L hL p := by
    have := small_of_hasCardinalLT.{w, u} hL
    obtain ⟨L', ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} L
    obtain ⟨φ, h, hφ⟩ := (exists_isColimitCocone_iff _).2
      (HasCardinalSmallColimits.exists_isColimit κ ((hasCardinalLT_N_uliftFunctor_obj_iff L').1
        ((hasCardinalLT_N_iff_of_iso e).2 hL)) (uliftFunctor.{u}.preimage (e.hom ≫ p)))
    refine (exists_isColimitCocone_iff _).1 ⟨join.map e.inv (𝟙 _) ≫ uliftCocone φ, ?_,
      (isColimitCocone_map_comp_iff _ _).2 ((isColimitCocone_uliftCocone_iff φ).2 hφ)⟩
    rw [join.inl_map_assoc, inl_uliftCocone, h, Functor.map_preimage, Iso.inv_hom_id_assoc]

/-- **The free completion under `κ`-small colimits is fully faithful.** -/
theorem isWeakHomotopyEquivalence_map_of_isColimitPresentation (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) {ι : Type w} {K : ι → SSet.{w}} (hK : IsCardinalShapeFamily κ K)
    {X B : SSet.{w}} [Quasicategory X] {k : X ⟶ B}
    (hk : IsColimitPresentation K (fun _ _ ↦ False) k) (x y : X _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y k) := by
  have := hk.quasicategory
  have : B.HasCardinalSmallColimits κ := (hK.hasColimitsOfShapes_iff _).1 hk.hasColimitsOfShapes
  -- A free completion with the universal property in the larger universe.
  obtain ⟨ι', K', hK'⟩ := exists_isCardinalShapeFamily.{w, w + 1} κ
  have := hK'.small
  obtain ⟨B₁, k₁, hk₁⟩ := exists_isColimitPresentation.{w, w + 1} K' X (fun _ _ ↦ False)
  have := hk₁.quasicategory
  have : (uliftFunctor.{w + 1}.obj B₁).HasCardinalSmallColimits κ :=
    (hK'.hasColimitsOfShapes_iff _).1 hk₁.hasColimitsOfShapes
  have : Quasicategory B₁ := (quasicategory_uliftFunctor_obj_iff B₁).1 inferInstance
  have hK'' (i : ι) : HasCardinalLT (uliftFunctor.{w + 1}.obj (K i)).N κ :=
    (hasCardinalLT_N_uliftFunctor_obj_iff (K i)).2 (hK.hasCardinalLT i)
  have hB₁ : HasColimitsOfShapes K B₁ := fun i f ↦ by
    obtain ⟨ψ, h, hψ⟩ := (exists_isColimitCocone_iff _).2
      (HasCardinalSmallColimits.exists_isColimit κ (hK'' i) (uliftFunctor.{w + 1}.map f))
    obtain ⟨φ, rfl⟩ := uliftCocone_bijective.2 ψ
    exact ⟨φ, uliftFunctor.{w + 1}.map_injective (by rw [← inl_uliftCocone, h]),
      (isColimitCocone_uliftCocone_iff φ).1 hψ⟩
  obtain ⟨l, hl, hl'⟩ := hk.exists_comp_eq hB₁ k₁ fun _ _ h ↦ h.elim
  obtain ⟨m, hm, hm'⟩ := hk₁.exists_comp_eq
    ((hK'.hasColimitsOfShapes_iff _).2 (hasCardinalSmallColimits_uliftFunctor_obj.{w, w + 1} B))
    (uliftFunctor.{w + 1}.map k) fun _ _ h ↦ h.elim
  obtain ⟨m, rfl⟩ := uliftFunctor.{w + 1, w}.map_surjective m
  replace hm : k₁ ≫ m = k := uliftFunctor.{w + 1, w}.map_injective (by rw [Functor.map_comp, hm])
  replace hm' : PreservesColimitsOfShapes K m := fun i φ hφ ↦ by
    have := ((hK'.preservesColimitsOfShapes_iff _).1 hm').isColimit_map (hK'' i)
      (Category.id_comp _) ((isColimitCocone_uliftCocone_iff φ).2 hφ)
    rw [← isColimitCocone_comp_iff, Equiv.apply_symm_apply] at this
    refine (isColimitCocone_uliftCocone_iff (φ ≫ m)).1 ?_
    rwa [uliftCocone_comp]
  have hlm : EquivalentFunctors (l ≫ m) (𝟙 B) :=
    equivalentFunctors_of_comp hk hk.hasColimitsOfShapes (hl'.comp hm')
      ((hK.preservesColimitsOfShapes_iff _).2 inferInstance)
      (.of_eq (by rw [Category.comp_id, reassoc_of% hl, hm]))
  refine isWeakHomotopyEquivalence_map_of_comp_of_comp k l m (fun a b ↦ ?_) (fun a b ↦
    (hlm.isWeakHomotopyEquivalence_map_iff a b).2 (by
      rw [rightMappingSpace.map_id]
      infer_instance)) x y
  rw [hl, ← rightMappingSpace.isWeakHomotopyEquivalence_map_uliftFunctor_map_iff.{w + 1}]
  exact isWeakHomotopyEquivalence_map_uliftFunctor hκ hκ' hK' hk₁ _ _

end SSet
