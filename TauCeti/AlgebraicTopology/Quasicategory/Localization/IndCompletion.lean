/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Accessible
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RaiseCardinal

/-!
# Ind-completions as accessible localizations

Let `C` be a `κ`-accessible quasicategory with small colimits, and let `S` be a full subcategory of
`C` on a class `P` of `κ`-compact objects. Suppose that `S` has `κ`-small colimits. The inclusion of
`S` in `C` need not preserve them. We localize `C` so that it does.

Let `W` be the class of edges `e : x ⟶ y` of `C` between `κ`-compact objects such that
`Hom(y, z) ⟶ Hom(x, z)` is a weak homotopy equivalence for every `z` in `S`
(`SSet.compactLocalEquivalences`). The objects of `S` are `W`-local by definition. If `c` is a
colimit cocone in `C` of a `κ`-small diagram in `S` and `d` is its colimit cocone in `S`, then the
comparison edge `c ⟶ d` lies in `W`, so the inclusion of `S` in the full subcategory `D` of
`W`-local objects preserves `κ`-small colimits.

If `S` is essentially small and every object of `C` is the colimit of a small diagram in `S`, then
`D` is `κ`-accessible with small colimits, and it is generated under `κ`-filtered colimits by `S`,
whose objects are `κ`-compact in `D`. So `D` is a model of `Ind_κ(S)`. When `C` is the quasicategory
of presheaves of spaces on a small quasicategory `A` with `κ`-small colimits and `S` is the image of
the Yoneda embedding, this constructs `Ind_κ(A)` as the localization of the presheaves at the edges
which express the preservation of `κ`-small colimits.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 5.5.1.1 and Proposition 5.3.5.11.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w u

namespace SSet

open HomotopyCategory QCat

/-- The edges between `κ`-compact objects of `C` which every object satisfying `P` sees as
equivalences. -/
@[expose] def compactLocalEquivalences {C : SSet.{u}} [C.Quasicategory] (P : C _⦋0⦌ → Prop)
    (κ : Cardinal.{w}) : Set (C _⦋1⦌) :=
  {s | ∀ ⦃x y : C _⦋0⦌⦄ (e : Edge x y), e.edge = s → IsCardinalCompact x κ ∧
    IsCardinalCompact y κ ∧ ∀ z, P z → IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e)}

section

variable {C : SSet.{u}} [C.Quasicategory] (P : C _⦋0⦌ → Prop) (κ : Cardinal.{w})

/-- The endpoints of the edges in `compactLocalEquivalences P κ` are `κ`-compact. -/
theorem hasCompactEndpoints_compactLocalEquivalences :
    HasCompactEndpoints (compactLocalEquivalences P κ) κ :=
  fun _ _ e he ↦ ⟨(he e rfl).1, (he e rfl).2.1⟩

variable {P} in
/-- The objects satisfying `P` are local for `compactLocalEquivalences P κ`. -/
theorem isLocalObject_compactLocalEquivalences {z : C _⦋0⦌} (hz : P z) :
    IsLocalObject (compactLocalEquivalences P κ) z :=
  fun _ _ e he ↦ (he e rfl).2.2 z hz

/-- The full subcategory on `P` is contained in the local objects for
`compactLocalEquivalences P κ`. -/
theorem fullEnhancedSubcategory_le_localObjects_compactLocalEquivalences :
    C.fullEnhancedSubcategory P ≤ localObjects (compactLocalEquivalences P κ) :=
  fullEnhancedSubcategory_mono fun _ ↦ isLocalObject_compactLocalEquivalences κ

end

variable {C : SSet.{max w u}} [C.Quasicategory] {P : C _⦋0⦌ → Prop} {κ : Cardinal.{w}}
  [IsCardinalAccessible C κ] [HasColimitsOfSize.{w, u} C]

/-- **Localization makes an inclusion preserve colimits.** Let `P` be a class of `κ`-compact objects
of a `κ`-accessible quasicategory with small colimits. The inclusion of the full subcategory on `P`
in the objects local for `compactLocalEquivalences P κ` preserves `κ`-small colimits. -/
theorem preservesCardinalSmallColimits_homOfLE_compactLocalEquivalences
    (hP : ∀ x, P x → IsCardinalCompact x κ) :
    PreservesCardinalSmallColimits (Subcomplex.homOfLE
      (fullEnhancedSubcategory_le_localObjects_compactLocalEquivalences P κ)) κ where
  isColimit_map K hK p q hq d hd := by
    let W := compactLocalEquivalences P κ
    have : Fact κ.IsRegular := ⟨IsCardinalAccessible.isRegular C⟩
    have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C) (κ := κ)
    let i := Subcomplex.homOfLE
      (fullEnhancedSubcategory_le_localObjects_compactLocalEquivalences P κ)
    have hi : i ≫ (localObjects W).ι = (C.fullEnhancedSubcategory P).ι := rfl
    obtain ⟨F, adj, hF⟩ := (hasCompactEndpoints_compactLocalEquivalences P κ
      ).exists_adjunction_localIncl (C := ⟨C, inferInstance⟩)
    let S := C.fullEnhancedSubcategory P
    obtain ⟨c, hc⟩ := HasCardinalSmallColimits.exists_isColimit κ hK (𝟙 K ≫ p ≫ S.ι)
    obtain ⟨u⟩ := hc.nonempty_edge ((coslice.map (𝟙 K) S.ι rfl).app _ d)
    let e := u.map (coslice.π (𝟙 K ≫ p ≫ S.ι))
    have hcomp (x : K _⦋0⦌) : IsCardinalCompact ((𝟙 K ≫ p ≫ S.ι).app _ x) κ :=
      hP _ ((mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (p.app _ x).property)
    have hd' : P ((coslice.π (𝟙 K ≫ p ≫ S.ι)).app _ ((coslice.map (𝟙 K) S.ι rfl).app _ d)) := by
      rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 ((coslice.π p).app _ d).property
    -- The comparison edge is inverted by the reflector onto the local objects.
    have he : (e.map F.hom).IsEquivalence := by
      refine (adj.isEquivalence_map_iff_forall_precomp e).2 fun z ↦
        (mem_localObjects_obj_zero_iff _).1 z.property e fun x y e' he' ↦ ?_
      obtain rfl := e'.src_eq.symm.trans ((congrArg (C.δ 1) he').trans e.src_eq)
      obtain rfl := e'.tgt_eq.symm.trans ((congrArg (C.δ 0) he').trans e.tgt_eq)
      obtain rfl : e' = e := Edge.ext he'
      exact ⟨.of_isColimit hK hcomp hc, hP _ hd', fun z hz ↦
        isWeakHomotopyEquivalence_precomp_of_isColimit_fullEnhancedSubcategory p rfl hc hd u _
          rfl hz⟩
    have hF' : S.ι ≫ F.hom = i := by
      rw [← hi, Category.assoc]
      erw [hF, Category.comp_id]
    have h : 𝟙 K ≫ (𝟙 K ≫ p ≫ S.ι) ≫ F.hom = q := by
      rw [← hq]
      change _ = 𝟙 K ≫ p ≫ i
      rw [← hF']
      simp only [Category.id_comp, Category.assoc]
    have hc' : coslice.IsColimit q ((coslice.map (𝟙 K) F.hom h).app _ c) := by
      subst h
      exact adj.leftAdjoint_isColimit_map hc
    have hdd : (coslice.map (𝟙 K) F.hom h).app _ ((coslice.map (𝟙 K) S.ι rfl).app _ d) =
        (coslice.map (𝟙 K) i hq).app _ d := by
      rw [← NatTrans.comp_app_apply,
        coslice.map_comp_map_eq (q := 𝟙 K ≫ p ≫ S.ι) rfl h (Category.comp_id _) hF' hq]
    rw [← hdd]
    refine (hc'.isColimit_iff_isEquivalence_map_π (u.map _)).2
      ((Edge.isEquivalence_iff_of_edge_eq ?_).1 he)
    change F.hom.app _ ((coslice.π (𝟙 K ≫ p ≫ S.ι)).app _ u.edge) =
      (coslice.π q).app _ ((coslice.map (𝟙 K) F.hom h).app _ u.edge)
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, coslice.map_π]

omit [IsCardinalAccessible C κ] [HasColimitsOfSize.{w, u} C] in
/-- A full subcategory of a full subcategory is a full subcategory of the ambient quasicategory. So
its homotopy category is essentially small if the one of the latter is. -/
private lemma essentiallySmall_nested {Q : C _⦋0⦌ → Prop} (h : ∀ x, P x → Q x)
    [EssentiallySmall.{w} (C.fullEnhancedSubcategory P : SSet).HomotopyCategory] :
    EssentiallySmall.{w} ((C.fullEnhancedSubcategory Q : SSet).fullEnhancedSubcategory
      (fun x ↦ P x.val) : SSet).HomotopyCategory := by
  let S : QCat := ⟨C.fullEnhancedSubcategory P, inferInstance⟩
  let T : QCat := ⟨(C.fullEnhancedSubcategory Q : SSet).fullEnhancedSubcategory
    (fun x ↦ P x.val), inferInstance⟩
  have hg : Subcomplex.range (((C.fullEnhancedSubcategory Q : SSet).fullEnhancedSubcategory
      (fun x ↦ P x.val)).ι ≫ (C.fullEnhancedSubcategory Q).ι) ≤ C.fullEnhancedSubcategory P :=
    (range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦
      (mem_fullEnhancedSubcategory_obj_zero_iff (X := (C.fullEnhancedSubcategory Q : SSet))
        (fun y ↦ P y.val) _).1 x.property
  let g : T ⟶ S := ObjectProperty.homMk (Subcomplex.lift _ hg)
  let g' : S ⟶ T := ObjectProperty.homMk (Subcomplex.lift
    (Subcomplex.homOfLE (fullEnhancedSubcategory_mono h))
      ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦
        (mem_fullEnhancedSubcategory_obj_zero_iff P x.val).1 x.property))
  have : IsIso g := ⟨g', by ext1; rfl, by ext1; rfl⟩
  have := (IsCategoricalEquivalence.of_isIso g).isEquivalence_mapHomotopyCategory
  exact (essentiallySmall_congr (mapHomotopyCategory g.hom).asEquivalence).2 ‹_›

variable [EssentiallySmall.{w} (C.fullEnhancedSubcategory P : SSet).HomotopyCategory]

/-- **Ind-completions are accessible localizations.** Let `P` be a class of `κ`-compact objects of a
`κ`-accessible quasicategory `C` with small colimits. Suppose that the full subcategory `S` on `P`
is essentially small with `κ`-small colimits, and that every object of `C` is the colimit of a small
diagram in `S`. Then the full subcategory of objects local for `compactLocalEquivalences P κ` is
`κ`-accessible, and it is generated under `κ`-filtered colimits by the objects of `S`, which are
`κ`-compact in it. -/
theorem isCardinalAccessible_localObjects_compactLocalEquivalences
    (hP : ∀ x, P x → IsCardinalCompact x κ)
    [HasCardinalSmallColimits (C.fullEnhancedSubcategory P : SSet) κ]
    (hgen : ∀ x : C _⦋0⦌, ∃ K : SSet.{max w u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧
      ∃ p : K ⟶ C, (∀ k, P (p.app _ k)) ∧ ∃ c, coslice.IsColimit p c ∧
        Nonempty (mk x ≅ mk ((coslice.π p).app _ c))) :
    IsCardinalAccessible (localObjects (compactLocalEquivalences P κ) : SSet) κ ∧
      (∀ x : (localObjects (compactLocalEquivalences P κ) : SSet) _⦋0⦌, P x.val →
        IsCardinalCompact x κ) ∧
      GeneratesUnderCardinalFilteredColimits
        {x : (localObjects (compactLocalEquivalences P κ) : SSet) _⦋0⦌ | P x.val} κ := by
  let W := compactLocalEquivalences P κ
  have hW : HasCompactEndpoints W κ := hasCompactEndpoints_compactLocalEquivalences P κ
  have hκ : κ.IsRegular := IsCardinalAccessible.isRegular C
  have := IsCardinalAccessible.isLocallySmall (C := C) (κ := κ)
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := C) (κ := κ)
  have : IsLocallySmall.{w} (localObjects W : SSet) :=
    isLocallySmall_fullEnhancedSubcategory.{w} C _
  have := hW.hasCardinalFilteredColimits
  have hle := fullEnhancedSubcategory_le_localObjects_compactLocalEquivalences P κ
  have hc (x : (localObjects W : SSet) _⦋0⦌) (hx : P x.val) : IsCardinalCompact x κ := by
    obtain ⟨F, adj, hF⟩ := hW.exists_adjunction_localIncl (C := ⟨C, inferInstance⟩)
    have : PreservesCardinalFilteredColimits (localIncl (C := ⟨C, inferInstance⟩) W).hom κ :=
      hW.preservesCardinalFilteredColimits
    have := hP _ hx
    have h := adj.isCardinalCompact_obj x.val κ
    have hx' : F.hom.app _ x.val = x :=
      congrArg (fun f ↦ (ConcreteCategory.hom (NatTrans.app f (op ⦋0⦌))) x) hF
    rwa [hx'] at h
  have : EssentiallySmall.{w} ((localObjects W : SSet).fullEnhancedSubcategory
      (fun x ↦ P x.val) : SSet).HomotopyCategory :=
    essentiallySmall_nested fun _ ↦ isLocalObject_compactLocalEquivalences κ
  have key := isCardinalAccessible_of_exists_isColimit.{w, u} (localObjects W : SSet) hκ
    (fun x ↦ P x.val) hc (fun Y hY p hp ↦ ?_) fun x ↦ ?_
  · exact ⟨key.1, hc, key.2⟩
  · obtain ⟨p, rfl⟩ : ∃ p' : Y ⟶ (C.fullEnhancedSubcategory P : SSet),
        p' ≫ Subcomplex.homOfLE hle = p :=
      ⟨Subcomplex.lift (p ≫ (localObjects W).ι)
        ((range_le_fullEnhancedSubcategory_iff _ _).2 hp), rfl⟩
    obtain ⟨d, hd⟩ := HasCardinalSmallColimits.exists_isColimit κ hY p
    have := preservesCardinalSmallColimits_homOfLE_compactLocalEquivalences hP
    refine ⟨_, PreservesCardinalSmallColimits.isColimit_map κ hY (Category.id_comp _) hd, ?_⟩
    rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 ((coslice.π p).app _ d).property
  · obtain ⟨K, hK, p, hp, c, hc, ⟨i⟩⟩ := hgen x.val
    obtain ⟨c, hc, hx⟩ := hc.exists_π_app_eq i.symm
    obtain ⟨p, rfl⟩ : ∃ p' : K ⟶ (localObjects W : SSet), p' ≫ (localObjects W).ι = p :=
      ⟨Subcomplex.lift p ((range_le_fullEnhancedSubcategory_iff _ _).2 fun k ↦
        isLocalObject_compactLocalEquivalences κ (hp k)), Subcomplex.lift_ι _ _⟩
    obtain ⟨d, hd, rfl⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq
      (IsLocalObject W) p c hc (hx ▸ (mem_localObjects_obj_zero_iff _).1 x.property)
    refine ⟨K, hK, p, hp, d, hd, ⟨eqToIso (congrArg mk (Subtype.ext ?_))⟩⟩
    exact hx.symm.trans (congrArg (fun f ↦ (ConcreteCategory.hom (NatTrans.app f (op ⦋0⦌))) d)
      (coslice.map_π (p := p) (𝟙 K) (localObjects W).ι (Category.id_comp _)))

end SSet
