/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Slice
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Diagram
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.AdjointFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Extension

/-!
# Functors of several variables on `κ`-presentable quasicategories

Let `C j` be finitely many `κ`-accessible quasicategories with small colimits, and `D` a locally
small quasicategory with small colimits. We show that restriction to `κ`-compact objects is a
trivial fibration from the quasicategory of functors `∏ C j ⟶ D` which preserve small colimits in
each variable to the quasicategory of functors `∏ (C j)^κ ⟶ D` which preserve `κ`-small colimits in
each variable.

## Main definitions

* `SSet.smallShape` and `SSet.filteredShape κ`: the shapes for small colimits and for small
  `κ`-filtered colimits.

## Main results

* `SSet.ColimitSketch.isLocalEquivalence_compactObjects`: `C` is obtained from `C^κ` by freely
  adjoining `κ`-filtered colimits.
* `SSet.ColimitSketch.isContinuous_pi_smallShape`: a functor of several variables which preserves
  `κ`-filtered colimits in each variable preserves small colimits in each variable, if its
  restriction to `κ`-compact objects preserves `κ`-small colimits in each variable.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.5.1.9.
* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w u w'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

section Shapes

variable {ι : Type w'} (K : ι → SSet.{u}) {X Y : SSet.{u}}

lemma hasColimitsOfShapes_iff_exists_isColimit : HasColimitsOfShapes K X ↔
    ∀ (i : ι) (f : K i ⟶ X), ∃ c, coslice.IsColimit f c :=
  forall_congr' fun _ ↦ forall_congr' fun f ↦ exists_isColimitCocone_iff f

lemma preservesColimitsOfShapes_iff_isColimit_map (p : X ⟶ Y) : PreservesColimitsOfShapes K p ↔
    ∀ (i : ι) (f : K i ⟶ X) (g : K i ⟶ Y) (h : 𝟙 _ ≫ f ≫ p = g) (c : (coslice f) _⦋0⦌),
      coslice.IsColimit f c → coslice.IsColimit g ((coslice.map (𝟙 _) p h).app _ c) := by
  refine ⟨fun H i f g h c hc ↦ (isColimitCocone_comp_iff c p h).1
    (H i _ ((isColimitCocone_iff c).2 hc)), fun H i φ hφ ↦ ?_⟩
  let c := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [← hc] at hφ ⊢
  exact (isColimitCocone_comp_iff c p (Category.id_comp _)).2
    (H i _ _ _ c ((isColimitCocone_iff c).1 hφ))

end Shapes

/-- The shapes of small colimits: the universe lifts of the simplicial sets in the universe `w`. -/
abbrev smallShape (L : SSet.{w}) : SSet.{max w u} := SSet.uliftFunctor.{u, w}.obj L

lemma hasColimitsOfShapes_smallShape_iff {X : SSet.{max w u}} :
    HasColimitsOfShapes smallShape.{w, u} X ↔ HasColimitsOfSize.{w, u} X :=
  (hasColimitsOfShapes_iff_exists_isColimit _).trans ⟨fun h ↦ ⟨fun L f ↦ h L f⟩,
    fun h _ f ↦ h.exists_isColimit f⟩

lemma preservesColimitsOfShapes_smallShape_iff {X Y : SSet.{max w u}} (p : X ⟶ Y) :
    PreservesColimitsOfShapes smallShape.{w, u} p ↔ PreservesColimitsOfSize.{w, u} p :=
  (preservesColimitsOfShapes_iff_isColimit_map _ p).trans
    ⟨fun h ↦ ⟨fun L f g h' c ↦ h L f g h' c⟩, fun h _ _ _ h' _ hc ↦ h.isColimit_map h' hc⟩

/-- The shapes of small `κ`-filtered colimits. -/
abbrev filteredShape (κ : Cardinal.{w}) :
    {K : SSet.{u} // Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧ K.IsCardinalFiltered κ} → SSet.{u} :=
  Subtype.val

lemma hasColimitsOfShapes_filteredShape_iff {κ : Cardinal.{w}} {X : SSet.{u}} :
    HasColimitsOfShapes (filteredShape κ) X ↔ HasCardinalFilteredColimits X κ :=
  (hasColimitsOfShapes_iff_exists_isColimit _).trans
    ⟨fun h ↦ ⟨fun K h₁ h₂ f ↦ h ⟨K, h₁, h₂⟩ f⟩, fun h K f ↦
      have := K.property.1
      have := K.property.2
      h.exists_isColimit f⟩

lemma preservesColimitsOfShapes_filteredShape_iff {κ : Cardinal.{w}} {X Y : SSet.{u}} (p : X ⟶ Y) :
    PreservesColimitsOfShapes (filteredShape κ) p ↔ PreservesCardinalFilteredColimits p κ :=
  (preservesColimitsOfShapes_iff_isColimit_map _ p).trans
    ⟨fun h ↦ ⟨fun K h₁ h₂ f g h' c ↦ h ⟨K, h₁, h₂⟩ f g h' c⟩, fun h K _ _ h' _ hc ↦
      have := K.property.1
      have := K.property.2
      h.isColimit_map h' hc⟩

namespace ColimitSketch

/-- A simplicial set without distinguished cocones. -/
@[expose, simps]
def discrete {ι : Type w'} (K : ι → SSet.{u}) (A : SSet.{u}) : ColimitSketch K where
  carrier := A
  rel _ _ := False

section

variable (C : SSet.{u}) (κ : Cardinal.{w}) {D : SSet.{u}}

private lemma exists_lift_filtered {T : SSet.{u}} (g : C ⊗ T ⟶ D)
    (hg : ∀ t : T _⦋0⦌, PreservesCardinalFilteredColimits (lift (𝟙 _) (const t) ≫ g) κ) :
    ∃ t : T ⟶ (cardinalFilteredColimitFunctors C D κ : SSet),
      t ≫ (cardinalFilteredColimitFunctors C D κ).ι = curry g :=
  ⟨Subcomplex.lift (curry g) (by
    rw [cardinalFilteredColimitFunctors_def]
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun s ↦ ?_
    rw [ihomObj₀Equiv_app, uncurry_curry]
    exact hg s), Subcomplex.lift_ι _ _⟩

variable [Quasicategory C] [IsCardinalAccessible C κ] [Quasicategory D]
  [HasCardinalFilteredColimits D κ]

private lemma exists_extension_compactObjects {S T : SSet.{u}} (j : S ⟶ T) [Mono j]
    (g : (C.compactObjects κ : SSet) ⊗ T ⟶ D) (h : C ⊗ S ⟶ D)
    (w : _ ◁ j ≫ g = (C.compactObjects κ).ι ▷ S ≫ h)
    (hh : ∀ s : S _⦋0⦌, PreservesCardinalFilteredColimits (lift (𝟙 _) (const s) ≫ h) κ) :
    ∃ l : C ⊗ T ⟶ D, _ ◁ j ≫ l = h ∧ (C.compactObjects κ).ι ▷ T ≫ l = g ∧
      ∀ t : T _⦋0⦌, PreservesCardinalFilteredColimits (lift (𝟙 _) (const t) ≫ l) κ := by
  obtain ⟨t, ht⟩ := exists_lift_filtered C κ h hh
  have sq : CommSq t j (restrictCompactObjects C D κ) (curry g) := ⟨by
    rw [restrictCompactObjects_def, ← Category.assoc, ht, ← curry_natural_left, w, curry_pre_app]⟩
  have := IsCardinalAccessible.rlp_restrictCompactObjects (C := C) (D := D) (κ := κ) j ‹Mono j›
  have h₁ := sq.fac_left
  have h₂ := sq.fac_right
  refine ⟨uncurry (sq.lift ≫ (cardinalFilteredColimitFunctors C D κ).ι), ?_, ?_, fun x ↦ ?_⟩
  · rw [← uncurry_natural_left, ← Category.assoc, h₁, ht, uncurry_curry]
  · rw [← uncurry_pre_app, Category.assoc, ← restrictCompactObjects_def, h₂, uncurry_curry]
  · rw [← ihomObj₀Equiv_app, ← mem_cardinalFilteredColimitFunctors_iff, Equiv.symm_apply_apply]
    exact (sq.lift.app _ x).property

private lemma isEquivalence_of_compactObjects {T : SSet.{u}} (g : C ⊗ T ⟶ D)
    (hg : ∀ t : T _⦋0⦌, PreservesCardinalFilteredColimits (lift (𝟙 _) (const t) ≫ g) κ)
    (e : T _⦋1⦌) (he : ∀ x : (C.compactObjects κ : SSet) _⦋0⦌,
      (Edge.mk' ((lift (const x.val) (𝟙 T) ≫ g).app _ e)).IsEquivalence)
    (y : C _⦋0⦌) : (Edge.mk' ((lift (const y) (𝟙 T) ≫ g).app _ e)).IsEquivalence := by
  obtain ⟨t, ht⟩ := exists_lift_filtered C κ g hg
  let q := restrictCompactObjects C D κ
  have hq : QCat.IsCategoricalEquivalence
      (X := ⟨(cardinalFilteredColimitFunctors C D κ : SSet), inferInstance⟩)
      (Y := ⟨(ihom (C.compactObjects κ : SSet)).obj D, inferInstance⟩) (ObjectProperty.homMk q) :=
    .of_rlp_monomorphisms (IsCardinalAccessible.rlp_restrictCompactObjects C D κ)
  have key (y : C _⦋0⦌) : (evalAt y D).app _ ((curry g).app _ e) =
      (lift (const y) (𝟙 T) ≫ g).app _ e := by
    rw [← NatTrans.comp_app_apply, curry_evalAt]
  have hc : ((Edge.mk' e).map t).IsEquivalence := by
    refine (hq.isEquivalence_map_iff _).1
      ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_)
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (he x)
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← key, ← ht]
    change _ = (t ≫ restrictCompactObjects C D κ ≫ evalAt x D).app _ e
    rw [restrictCompactObjects_def, Category.assoc, pre_app_comp_evalAt]
    rfl
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    ((hc.map (cardinalFilteredColimitFunctors C D κ).ι).map (evalAt y D))
  rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← key, ← ht]
  rfl

/-- **`C` is the free completion of `C^κ` under `κ`-filtered colimits**, for a `κ`-accessible
quasicategory `C`. -/
theorem isLocalEquivalence_compactObjects :
    IsLocalEquivalence (X := .discrete (filteredShape κ) (C.compactObjects κ))
      (Y := .ofSSet (filteredShape κ) C) (C.compactObjects κ).ι where
  isContinuous_comp _ _ _ _ _ h := h.elim
  exists_extension {D} _ hD S T j _ g h w _ hh := by
    have := hasColimitsOfShapes_filteredShape_iff.1 hD
    obtain ⟨l, h₁, h₂, h₃⟩ := exists_extension_compactObjects C κ j g h w fun s ↦
      (preservesColimitsOfShapes_filteredShape_iff _).1 (hh s)
    exact ⟨l, h₁, h₂, fun t ↦ (preservesColimitsOfShapes_filteredShape_iff _).2 (h₃ t)⟩
  isEquivalence {D} _ hD T g hg e he y :=
    have := hasColimitsOfShapes_filteredShape_iff.1 hD
    isEquivalence_of_compactObjects C κ g
      (fun t ↦ (preservesColimitsOfShapes_filteredShape_iff _).1 (hg t)) e he y

end

/-- Lifting properties of restrictions of a map to full subcategories. -/
private lemma rlp_fullEnhancedSubcategory_map {A B : SSet.{u}} (f : A ⟶ B) {P P' : A _⦋0⦌ → Prop}
    {Q Q' : B _⦋0⦌ → Prop} (hf : ∀ a, P a → Q (f.app _ a)) (hf' : ∀ a, P' a → Q' (f.app _ a))
    (hP : ∀ a, P' a → P a) (hQ : ∀ b, Q' b → Q b) (h : ∀ a, P a → Q' (f.app _ a) → P' a)
    (H : (MorphismProperty.monomorphisms SSet).rlp (fullEnhancedSubcategory.map f hf)) :
    (MorphismProperty.monomorphisms SSet).rlp (fullEnhancedSubcategory.map f hf') := by
  intro S T j hj
  refine ⟨fun {t b} sq ↦ ?_⟩
  let i := fullEnhancedSubcategory.map (𝟙 A) (P := P') (Q := P) hP
  let i' := fullEnhancedSubcategory.map (𝟙 B) (P := Q') (Q := Q) hQ
  have hi : i ≫ Subcomplex.ι _ = Subcomplex.ι _ :=
    (fullEnhancedSubcategory.map_ι _ _).trans (Category.comp_id _)
  have hi' : i' ≫ Subcomplex.ι _ = Subcomplex.ι _ :=
    (fullEnhancedSubcategory.map_ι _ _).trans (Category.comp_id _)
  have sq' : CommSq (t ≫ i) j (fullEnhancedSubcategory.map f hf) (b ≫ i') := ⟨by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, fullEnhancedSubcategory.map_ι, hi', ← Category.assoc i, hi,
      ← fullEnhancedSubcategory.map_ι f hf', ← Category.assoc, sq.w, Category.assoc]⟩
  have := H j hj
  have h₁ := sq'.fac_left
  have h₂ : (sq'.lift ≫ Subcomplex.ι _) ≫ f = b ≫ Subcomplex.ι _ := by
    rw [Category.assoc, ← fullEnhancedSubcategory.map_ι f hf, ← Category.assoc, sq'.fac_right,
      Category.assoc, hi']
  have hl : Subcomplex.range (sq'.lift ≫ Subcomplex.ι _) ≤ A.fullEnhancedSubcategory P' :=
    (range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦ by
      refine h _ ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (sq'.lift.app _ x).property) ?_
      rw [← NatTrans.comp_app_apply, h₂]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (b.app _ x).property
  refine ⟨⟨Subcomplex.lift _ hl, ?_, ?_⟩⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, ← Category.assoc, h₁,
      Category.assoc, hi]
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, fullEnhancedSubcategory.map_ι,
      ← Category.assoc, Subcomplex.lift_ι, h₂]

section Single

variable (C : SSet.{max w u}) [Quasicategory C] (κ : Cardinal.{w}) [IsCardinalAccessible C κ]
  [HasColimitsOfSize.{w, u} C] {D : SSet.{max w u}} [Quasicategory D] {ι : Type w'}
  {K : ι → SSet.{max w u}} (hK : IsCardinalShapeFamily κ K)

include hK in
omit [Quasicategory D] in
/-- Restriction to `κ`-compact objects takes functors that preserve small colimits to functors that
preserve `κ`-small colimits. -/
lemma isContinuous_ι_comp (f : C ⟶ D) (hf : (ofSSet smallShape.{w, u} C).IsContinuous f) :
    (ofSSet K (C.compactObjects κ)).IsContinuous ((C.compactObjects κ).ι ≫ f) := by
  refine (hK.preservesColimitsOfShapes_iff _).2 ?_
  have : PreservesColimitsOfSize.{w, u} f := (preservesColimitsOfShapes_smallShape_iff _).1 hf
  have := PreservesCardinalSmallColimits.of_preservesColimitsOfSize.{w, u} f κ
  exact PreservesCardinalSmallColimits.comp (C.compactObjects κ).ι f

omit [Quasicategory C] [IsCardinalAccessible C κ] [HasColimitsOfSize.{w, u} C] [Quasicategory D] in
private lemma isContinuous_filteredShape (f : C ⟶ D)
    (hf : (ofSSet smallShape.{w, u} C).IsContinuous f) :
    (ofSSet (filteredShape κ) C).IsContinuous f := by
  have : PreservesColimitsOfSize.{w, u} f := (preservesColimitsOfShapes_smallShape_iff _).1 hf
  exact (preservesColimitsOfShapes_filteredShape_iff _).2
    (PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, u} f κ)

include hK in
private lemma isContinuous_of_restrict_ι [IsLocallySmall.{w} D] (F : ((ihom C).obj D) _⦋0⦌)
    (hF : (ofSSet (filteredShape κ) C).IsContinuous (ihomObj₀Equiv _ _ F))
    (hF' : (ofSSet K (C.compactObjects κ)).IsContinuous
      (ihomObj₀Equiv _ _ (((pre (C.compactObjects κ).ι).app D).app _ F))) :
    (ofSSet smallShape.{w, u} C).IsContinuous (ihomObj₀Equiv _ _ F) := by
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
  rw [pre_app_app_ihomObj₀Equiv_symm] at hF'
  have h₁ := Equiv.apply_symm_apply (ihomObj₀Equiv C D) f
  refine (congrArg (ofSSet smallShape.{w, u} C).IsContinuous h₁).mpr ?_
  let G : (⟨C, inferInstance⟩ : QCat) ⟶ ⟨D, inferInstance⟩ := ObjectProperty.homMk f
  have : PreservesCardinalFilteredColimits G.hom κ :=
    (preservesColimitsOfShapes_filteredShape_iff _).1
      ((congrArg (ofSSet (filteredShape κ) C).IsContinuous h₁).mp hF)
  have : PreservesCardinalSmallColimits ((C.compactObjects κ).ι ≫ G.hom) κ :=
    (hK.preservesColimitsOfShapes_iff _).1 ((congrArg (ofSSet K (C.compactObjects κ)).IsContinuous
      (Equiv.apply_symm_apply (ihomObj₀Equiv _ D) _)).mp hF')
  exact (preservesColimitsOfShapes_smallShape_iff _).2
    (QCat.preservesColimitsOfSize_of_preservesCardinalSmallColimits (κ := κ) G)

/-- **Extension from compact objects.** Let `C` be a `κ`-accessible quasicategory with small
colimits, and `D` a locally small quasicategory with small colimits. Restriction to `κ`-compact
objects is a trivial fibration from the quasicategory of functors `C ⟶ D` that preserve small
colimits to the quasicategory of functors `C^κ ⟶ D` that preserve `κ`-small colimits. -/
theorem rlp_restrictFunctors_ι [IsLocallySmall.{w} D] [HasColimitsOfSize.{w, u} D] :
    (MorphismProperty.monomorphisms SSet).rlp (restrictFunctors
      (X := .ofSSet K (C.compactObjects κ)) (Y := .ofSSet smallShape.{w, u} C) (D := D)
      (C.compactObjects κ).ι (isContinuous_ι_comp C κ hK)) := by
  have hD : HasColimitsOfShapes (filteredShape κ) D :=
    hasColimitsOfShapes_filteredShape_iff.2
      (HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} D κ)
  exact rlp_fullEnhancedSubcategory_map _ _ _ (fun F ↦ isContinuous_filteredShape C κ _)
    (fun F _ _ _ h ↦ h.elim) (isContinuous_of_restrict_ι C κ hK)
      ((isLocalEquivalence_compactObjects C κ).rlp_restrict hD)

end Single

section Pi

variable {J : Type} (C : J → SSet.{max w u}) [∀ j, Quasicategory (C j)] (κ : Cardinal.{w})
  [∀ j, IsCardinalAccessible (C j) κ] [∀ j, HasColimitsOfSize.{w, u} (C j)]
  {D : SSet.{max w u}} [Quasicategory D]

variable {C κ} in
/-- **Detection of colimits in each variable on compact objects.** Let `f : ∏ C j ⟶ D` be a functor
to a locally small quasicategory which preserves `κ`-filtered colimits in each variable. If its
restriction to `κ`-compact objects preserves `κ`-small colimits in each variable, then `f`
preserves small colimits in each variable. -/
theorem isContinuous_pi_smallShape [Finite J] [DecidableEq J] [IsLocallySmall.{w} D]
    (f : piObj C ⟶ D)
    (hf : (ColimitSketch.pi fun j ↦ .ofSSet (filteredShape κ) (C j)).IsContinuous f)
    (hf' : ∀ (j) (x : ∀ j, ((C j).compactObjects κ : SSet) _⦋0⦌), PreservesCardinalSmallColimits
      (piObj.slice j x ≫ piObj.map (fun j ↦ ((C j).compactObjects κ).ι) ≫ f) κ) :
    (ColimitSketch.pi fun j ↦ .ofSSet smallShape.{w, u} (C j)).IsContinuous f := by
  have hf := (isContinuous_pi_iff (X := fun j ↦ .ofSSet (filteredShape κ) (C j)) f).1 hf
  refine (isContinuous_pi_iff (X := fun j ↦ .ofSSet smallShape.{w, u} (C j)) f).2 fun j x ↦ ?_
  have := Fintype.ofFinite J
  suffices H : ∀ (S : Finset J) (j : J) (x : ∀ j, C j _⦋0⦌),
      (∀ j', j ≠ j' → j' ∉ S → IsCardinalCompact (x j') κ) →
        (ofSSet smallShape.{w, u} (C j)).IsContinuous (piObj.slice j x ≫ f) from
    H Finset.univ j x fun j' _ h ↦ (h (Finset.mem_univ j')).elim
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro j x hx
    -- Replace the irrelevant component `x j` by a compact object.
    obtain ⟨c⟩ : Nonempty (((C j).compactObjects κ : SSet) _⦋0⦌) := by
      obtain ⟨L, _, _, p, -⟩ := IsCardinalAccessible.exists_isColimit_compactObjects (κ := κ) (x j)
      exact (IsCardinalFiltered.nonempty (K := L) (κ := κ)
        (IsCardinalAccessible.isRegular (C j)).ne_zero).map fun l ↦ p.app _ l
    let y : ∀ j, ((C j).compactObjects κ : SSet) _⦋0⦌ := fun j' ↦
      if h : j = j' then h ▸ c else
        ⟨x j', (mem_compactObjects_obj_zero_iff _).2 (hx j' h (Finset.notMem_empty _))⟩
    have hy : piObj.slice j x = piObj.slice j fun j ↦ (y j).val :=
      piObj.slice_congr fun j' h ↦ by simp only [y, dite_eq_right h]
    let G : (⟨C j, inferInstance⟩ : QCat) ⟶ ⟨D, inferInstance⟩ :=
      ObjectProperty.homMk (piObj.slice j x ≫ f)
    have h₁ : PreservesCardinalFilteredColimits G.hom κ :=
      (preservesColimitsOfShapes_filteredShape_iff _).1 (hf j x)
    have h₂ : PreservesCardinalSmallColimits
        (((C j).compactObjects κ).ι ≫ G.hom) κ := by
      have := hf' j y
      rw [piObj.slice_map_assoc] at this
      exact (congrArg (fun q ↦ PreservesCardinalSmallColimits
        (((C j).compactObjects κ).ι ≫ q ≫ f) κ) hy).mpr this
    exact (preservesColimitsOfShapes_smallShape_iff _).2
      (QCat.preservesColimitsOfSize_of_preservesCardinalSmallColimits (κ := κ) G)
  | insert a S ha ih =>
    intro j x hx
    by_cases hj : j = a
    · subst hj
      exact ih j x fun j' h h' ↦ hx j' h fun h'' ↦
        (Finset.mem_insert.1 h'').elim (fun e ↦ h e.symm) h'
    obtain ⟨L, h₁, h₂, p, c, hc, hc'⟩ := IsCardinalAccessible.exists_isColimit_compactObjects
      (κ := κ) (x a)
    have := isContinuous_slice_update (X := fun j ↦ .ofSSet smallShape.{w, u} (C j)) hj f x
      (coslice.objEquiv c).val (fun z ↦ hf a _ ⟨L, h₁, h₂⟩ _ ((isColimitCocone_iff c).2 hc))
      (fun l ↦ ih j _ fun j' h h' ↦ ?_) hc'
    · exact (congrArg (fun y ↦ (ofSSet smallShape.{w, u} (C j)).IsContinuous (piObj.slice j y ≫ f))
        (Function.update_eq_self a x)).mp this
    · by_cases hj' : j' = a
      · subst hj'
        refine (congrArg (IsCardinalCompact · κ) ((Function.update_self j' _ x).trans
          (congrArg (fun q ↦ q.app _ l) (coslice.objEquiv c).property))).mpr ?_
        exact (mem_compactObjects_obj_zero_iff _).1 (p.app _ l).property
      · refine (congrArg (IsCardinalCompact · κ) (Function.update_of_ne hj' _ _)).mpr ?_
        exact hx j' h fun h'' ↦ (Finset.mem_insert.1 h'').elim hj' h'

omit [Quasicategory D] in
/-- Restriction to `κ`-compact objects takes functors that preserve small colimits in each variable
to functors that preserve `κ`-small colimits in each variable. -/
lemma isContinuous_piObjMap_ι_comp {ι : Type w'} {K : ι → SSet.{max w u}}
    (hK : IsCardinalShapeFamily κ K) (f : piObj C ⟶ D)
    (hf : (ColimitSketch.pi fun j ↦ .ofSSet smallShape.{w, u} (C j)).IsContinuous f) :
    (ColimitSketch.pi fun j ↦ .ofSSet K ((C j).compactObjects κ)).IsContinuous
      (piObj.map (fun j ↦ ((C j).compactObjects κ).ι) ≫ f) := by
  classical
  refine (isContinuous_pi_iff (X := fun j ↦ .ofSSet K ((C j).compactObjects κ)) _).2 fun j x ↦ ?_
  refine (hK.preservesColimitsOfShapes_iff _).2 ?_
  refine (congrArg (PreservesCardinalSmallColimits · κ)
    (piObj.slice_map_assoc (fun j ↦ ((C j).compactObjects κ).ι) j x f)).mpr ?_
  have h : PreservesColimitsOfSize.{w, u} (piObj.slice j (fun j ↦ (x j).val) ≫ f) :=
    (preservesColimitsOfShapes_smallShape_iff _).1 ((isContinuous_pi_iff
      (X := fun j ↦ .ofSSet smallShape.{w, u} (C j)) f).1 hf j fun j ↦ (x j).val)
  have := PreservesCardinalSmallColimits.of_preservesColimitsOfSize.{w, u}
    (piObj.slice j (fun j ↦ (x j).val) ≫ f) κ
  exact PreservesCardinalSmallColimits.comp ((C j).compactObjects κ).ι
    (piObj.slice j (fun j ↦ (x j).val) ≫ f)

omit [∀ j, Quasicategory (C j)] [∀ j, IsCardinalAccessible (C j) κ]
  [∀ j, HasColimitsOfSize.{w, u} (C j)] [Quasicategory D] in
private lemma isContinuous_pi_filteredShape (f : piObj C ⟶ D)
    (hf : (ColimitSketch.pi fun j ↦ .ofSSet smallShape.{w, u} (C j)).IsContinuous f) :
    (ColimitSketch.pi fun j ↦ .ofSSet (filteredShape κ) (C j)).IsContinuous f := by
  classical
  refine (isContinuous_pi_iff (X := fun j ↦ .ofSSet (filteredShape κ) (C j)) f).2 fun j x ↦ ?_
  have : PreservesColimitsOfSize.{w, u} (piObj.slice j x ≫ f) :=
    (preservesColimitsOfShapes_smallShape_iff _).1 ((isContinuous_pi_iff
      (X := fun j ↦ .ofSSet smallShape.{w, u} (C j)) f).1 hf j x)
  exact (preservesColimitsOfShapes_filteredShape_iff _).2
    (PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, u} _ κ)

private lemma isContinuous_of_restrict [Finite J] {ι : Type w'} {K : ι → SSet.{max w u}}
    (hK : IsCardinalShapeFamily κ K) [IsLocallySmall.{w} D] (F : ((ihom (piObj C)).obj D) _⦋0⦌)
    (hF : (ColimitSketch.pi fun j ↦ .ofSSet (filteredShape κ) (C j)).IsContinuous
      (ihomObj₀Equiv _ _ F))
    (hF' : (ColimitSketch.pi fun j ↦ .ofSSet K ((C j).compactObjects κ)).IsContinuous
      (ihomObj₀Equiv _ _ (((pre (piObj.map fun j ↦ ((C j).compactObjects κ).ι)).app D).app _ F))) :
    (ColimitSketch.pi fun j ↦ .ofSSet smallShape.{w, u} (C j)).IsContinuous
      (ihomObj₀Equiv _ _ F) := by
  classical
  obtain ⟨f, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
  have h := (pre_app_app_ihomObj₀Equiv_symm (piObj.map fun j ↦ ((C j).compactObjects κ).ι) f)
  have hF' := (congrArg (fun F ↦ (ColimitSketch.pi fun j ↦
    .ofSSet K ((C j).compactObjects κ)).IsContinuous (ihomObj₀Equiv _ _ F)) h).mp hF'
  have h₁ := Equiv.apply_symm_apply (ihomObj₀Equiv (piObj C) D) f
  refine (congrArg (ColimitSketch.pi fun j ↦
    .ofSSet smallShape.{w, u} (C j)).IsContinuous h₁).mpr ?_
  have hF := (congrArg (ColimitSketch.pi fun j ↦
    .ofSSet (filteredShape κ) (C j)).IsContinuous h₁).mp hF
  have hF' := (congrArg (ColimitSketch.pi fun j ↦ .ofSSet K ((C j).compactObjects κ)).IsContinuous
    (Equiv.apply_symm_apply (ihomObj₀Equiv _ D) _)).mp hF'
  exact isContinuous_pi_smallShape _ hF fun j x ↦ (hK.preservesColimitsOfShapes_iff _).1
    ((isContinuous_pi_iff (X := fun j ↦ .ofSSet K ((C j).compactObjects κ)) _).1 hF' j x)

/-- **Extension from compact objects in each variable.** Let `C j` be finitely many `κ`-accessible
quasicategories with small colimits, and `D` a locally small quasicategory with small colimits.
Restriction to `κ`-compact objects is a trivial fibration from the quasicategory of functors
`∏ C j ⟶ D` that preserve small colimits in each variable to the quasicategory of functors
`∏ (C j)^κ ⟶ D` that preserve `κ`-small colimits in each variable. -/
theorem rlp_restrictFunctors_compactObjects [Finite J] {ι : Type w'} {K : ι → SSet.{max w u}}
    (hK : IsCardinalShapeFamily κ K) [IsLocallySmall.{w} D] [HasColimitsOfSize.{w, u} D] :
    (MorphismProperty.monomorphisms SSet).rlp (restrictFunctors
      (X := .pi fun j ↦ .ofSSet K ((C j).compactObjects κ))
      (Y := .pi fun j ↦ .ofSSet smallShape.{w, u} (C j)) (D := D)
      (piObj.map fun j ↦ ((C j).compactObjects κ).ι) (isContinuous_piObjMap_ι_comp C κ hK)) := by
  classical
  have hD : HasColimitsOfShapes (filteredShape κ) D :=
    hasColimitsOfShapes_filteredShape_iff.2
      (HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} D κ)
  have H := (IsLocalEquivalence.pi (X := fun j ↦ .discrete (filteredShape κ)
    ((C j).compactObjects κ)) (Y := fun j ↦ .ofSSet (filteredShape κ) (C j))
    (k := fun j ↦ ((C j).compactObjects κ).ι) fun j ↦
      isLocalEquivalence_compactObjects (C j) κ).rlp_restrict hD
  exact rlp_fullEnhancedSubcategory_map _ _ _ (fun F ↦ isContinuous_pi_filteredShape C κ _)
    (fun F _ _ _ ⟨_, h, _⟩ ↦ h.elim) (isContinuous_of_restrict C κ hK) H

end Pi

end ColimitSketch

end SSet

end
