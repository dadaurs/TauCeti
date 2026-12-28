/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Comma

/-!
# Compact objects of full subcategories

Let `S` be a full subcategory of a quasicategory `D`. The mapping spaces of `S` are those of `D`.
Hence an edge of `S` is an equivalence as seen from an object of `S` exactly when it is one in `D`
(`SSet.Edge.isEquivalenceFrom_map_fullEnhancedSubcategory_ι_iff`). If `S` has `κ`-filtered colimits
and the inclusion preserves them, then an object of `S` which is `κ`-compact in `D` is `κ`-compact
in `S` (`SSet.IsCardinalCompact.of_fullEnhancedSubcategory`).
-/

public section

universe w u

open CategoryTheory Limits Simplicial

namespace SSet

variable {D : SSet.{u}} {P : D _⦋0⦌ → Prop}

private lemma comma.isPullback_ι {K : SSet.{u}} (f : K ⟶ D.fullEnhancedSubcategory P)
    (y : (D.fullEnhancedSubcategory P : SSet) _⦋0⦌) {q : Δ[0] ⟶ D} (hq : q = const y.val) :
    IsPullback (toCoslice f y ≫ coslice.map (𝟙 _) (D.fullEnhancedSubcategory P).ι
        (by rw [Category.id_comp, const_comp, hq]; rfl)) (π f y)
      (coslice.π q) (f ≫ (D.fullEnhancedSubcategory P).ι) :=
  (((comma.isPullback f y).flip.paste_horiz
    (coslice.isPullback_map_fullEnhancedSubcategory_ι P (const y) _).flip.flip))

/-- The maps of comma simplicial sets of a full subcategory are those of the ambient simplicial
set. -/
private lemma comma.isWeakHomotopyEquivalence_map_fullEnhancedSubcategory_ι_iff {K L : SSet.{u}}
    (a : L ⟶ K) {f : K ⟶ D.fullEnhancedSubcategory P} {f' : L ⟶ D.fullEnhancedSubcategory P}
    (h : a ≫ f = f') (y : (D.fullEnhancedSubcategory P : SSet) _⦋0⦌) {i : K ⟶ D} {i' : L ⟶ D}
    (hi : f ≫ (D.fullEnhancedSubcategory P).ι = i) (h' : a ≫ i = i') :
    IsWeakHomotopyEquivalence (comma.map (b := y.val) a h') ↔
      IsWeakHomotopyEquivalence (comma.map (b := y) a h) := by
  subst hi h
  obtain rfl : (a ≫ f) ≫ (D.fullEnhancedSubcategory P).ι = i' := by rw [← h', Category.assoc]
  let j {M : SSet.{u}} (g : M ⟶ D.fullEnhancedSubcategory P) :=
    (comma.isPullback_ι g y rfl).isoIsPullback _ _
      (comma.isPullback (g ≫ (D.fullEnhancedSubcategory P).ι) y.val).flip
  have hc : comma.map (b := y) a rfl ≫ (j f).hom = (j (a ≫ f)).hom ≫ comma.map a h' := by
    refine (comma.isPullback _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, comma.map_π, IsPullback.isoIsPullback_hom_snd,
        IsPullback.isoIsPullback_hom_snd_assoc, comma.map_π]
    · rw [Category.assoc, Category.assoc, comma.map_toCoslice, IsPullback.isoIsPullback_hom_fst,
        IsPullback.isoIsPullback_hom_fst, comma.map_toCoslice_assoc]
  constructor
  · intro _
    have : IsWeakHomotopyEquivalence (comma.map (b := y) a rfl ≫ (j f).hom) := by
      rw [hc]
      infer_instance
    exact .of_postcomp _ (j f).hom
  · intro _
    have : IsWeakHomotopyEquivalence ((j (a ≫ f)).hom ≫ comma.map (b := y.val) a h') := by
      rw [← hc]
      infer_instance
    exact .of_precomp (j (a ≫ f)).hom _

/-- An edge of a full subcategory is an equivalence as seen from an object of the full subcategory
exactly when it is one in the ambient quasicategory. -/
theorem Edge.isEquivalenceFrom_map_fullEnhancedSubcategory_ι_iff
    {y z : (D.fullEnhancedSubcategory P : SSet) _⦋0⦌} (e : Edge y z)
    (x : (D.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    (e.map (D.fullEnhancedSubcategory P).ι).IsEquivalenceFrom x.val ↔ e.IsEquivalenceFrom x := by
  rw [isEquivalenceFrom_iff _ _ rfl rfl, isEquivalenceFrom_iff _ _ rfl rfl]
  exact comma.isWeakHomotopyEquivalence_map_fullEnhancedSubcategory_ι_iff _ _ _
    (by rw [Edge.map_edge, yonedaEquiv_symm_comp]) _

/-- **Compact objects of full subcategories.** Let `S` be a full subcategory of `D` with
`κ`-filtered colimits which are preserved by the inclusion. An object of `S` which is `κ`-compact in
`D` is `κ`-compact in `S`. -/
theorem IsCardinalCompact.of_fullEnhancedSubcategory {κ : Cardinal.{w}}
    [(D.fullEnhancedSubcategory P : SSet).HasCardinalFilteredColimits κ]
    [PreservesCardinalFilteredColimits (D.fullEnhancedSubcategory P).ι κ]
    {x : (D.fullEnhancedSubcategory P : SSet) _⦋0⦌} (hx : IsCardinalCompact x.val κ) :
    IsCardinalCompact x κ where
  hasCardinalFilteredColimits := inferInstance
  isWeakHomotopyEquivalence_map K _ _ p c hc := by
    have h := hx.isWeakHomotopyEquivalence_map
      (PreservesCardinalFilteredColimits.isColimit_map (κ := κ)
        (f := (D.fullEnhancedSubcategory P).ι) (Category.id_comp _) hc)
    exact (comma.isWeakHomotopyEquivalence_map_fullEnhancedSubcategory_ι_iff _ _ _ (by
      rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp]) _).1 h

end SSet

end
