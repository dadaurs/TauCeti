/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Reflection
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Preservation

/-!
# Descent of colimit preservation through a reflection

For a functor out of a reflective subcategory, preservation can be tested
after precomposition with the reflector. The inclusion need not preserve
the colimits under consideration.
-/

public section

open CategoryTheory SSet Simplicial

universe w u

namespace SSet.coslice

/-- For a fixed diagram, preservation can be checked on one colimit cocone. -/
lemma isColimit_map_of_isColimit_map {K C D : SSet.{u}} [D.Quasicategory]
    {p : K ⟶ C} {q : K ⟶ D} {f : C ⟶ D} {h : 𝟙 K ≫ p ≫ f = q}
    {c d : (coslice p) _⦋0⦌} (hc : IsColimit p c) (hd : IsColimit p d)
    (he : IsColimit q ((map (𝟙 K) f h).app _ c)) :
    IsColimit q ((map (𝟙 K) f h).app _ d) := by
  rw [isColimit_iff] at hc hd he ⊢
  obtain ⟨e⟩ := hc.nonempty_edge d
  obtain ⟨i⟩ := hc.nonempty_invStruct hd e
  exact (i.isEquivalence.map (map (𝟙 K) f h)).isInitialVertex_iff.mp he

end SSet.coslice

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  [SSet.IsFullyFaithful G.hom] {E : SSet.{u}} [E.Quasicategory] (L : D.obj ⟶ E)

include adj in
/-- If a diagram after inclusion has a colimit and the composite preserves
that colimit, the functor preserves the colimit of the original diagram. -/
theorem isColimit_map_of_comp_reflector {K : SSet.{u}} {p : K ⟶ D.obj}
    {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c)
    {d : (coslice (p ≫ G.hom)) _⦋0⦌} (hd : coslice.IsColimit (p ≫ G.hom) d)
    (he : coslice.IsColimit ((p ≫ G.hom) ≫ F.hom ≫ L)
      ((coslice.map (𝟙 K) (F.hom ≫ L) (Category.id_comp _)).app _ d)) :
    coslice.IsColimit (p ≫ L) ((coslice.map (𝟙 K) L (Category.id_comp _)).app _ c) := by
  obtain ⟨H, hH⟩ := adj.exists_homotopy_counit_of_isFullyFaithful
  have h₁ : 𝟙 K ≫ p ≫ G.hom ≫ F.hom = (p ≫ G.hom) ≫ F.hom := by simp
  have h₂ : 𝟙 K ≫ p ≫ 𝟙 D.obj = p := by simp
  have hc' := (coslice.isColimit_map_iff_of_pointwiseEquivalence H hH h₁ h₂ c).mpr
    ((coslice.isColimit_map_iff_of_isIso (𝟙 K) (𝟙 D.obj) h₂ c).mpr hc)
  have h₃ : 𝟙 K ≫ p ≫ (G.hom ≫ F.hom) ≫ L = (p ≫ G.hom) ≫ F.hom ≫ L := by simp
  have h₄ : 𝟙 K ≫ p ≫ 𝟙 D.obj ≫ L = p ≫ L := by simp
  have ht := coslice.isColimit_map_iff_of_pointwiseEquivalence (H.postcomp L)
    (fun x ↦ by rw [Homotopy.component_postcomp]; exact (hH x).map L) h₃ h₄ c
  simp only [Category.id_comp] at ht
  apply ht.mp
  have h₅ : 𝟙 K ≫ ((p ≫ G.hom) ≫ F.hom) ≫ L = (p ≫ G.hom) ≫ F.hom ≫ L := by simp
  have hm := coslice.isColimit_map_of_isColimit_map (f := L) (h := h₅)
    (adj.leftAdjoint_isColimit_map hd) hc'
  simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coslice.map_comp,
    Category.comp_id] at hm
  exact hm he

include adj in
/-- Descent of preservation at a fixed cardinal, with only the corresponding
filtered colimits required in the ambient quasicategory. -/
theorem preservesCardinalFilteredColimits_comp_reflector_iff (κ : Cardinal.{w})
    [SSet.HasCardinalFilteredColimits C.obj κ] :
    SSet.PreservesCardinalFilteredColimits (F.hom ≫ L) κ ↔
      SSet.PreservesCardinalFilteredColimits L κ := by
  constructor
  · intro h
    refine ⟨fun K _ _ p q hq c hc ↦ ?_⟩
    rw [Category.id_comp] at hq
    subst q
    obtain ⟨d, hd⟩ := SSet.HasCardinalFilteredColimits.exists_isColimit κ (p ≫ G.hom)
    exact adj.isColimit_map_of_comp_reflector L hc hd (h.isColimit_map (Category.id_comp _) hd)
  · intro h
    have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
    infer_instance

include adj in
/-- Accessibility descends if the ambient quasicategory admits filtered
colimits at some cardinal. -/
theorem isAccessibleFunctor_comp_reflector_iff (κ : Cardinal.{w})
    [SSet.HasCardinalFilteredColimits C.obj κ] :
    IsAccessibleFunctor.{w} (F.hom ≫ L) ↔ IsAccessibleFunctor.{w} L := by
  constructor
  · intro h
    obtain ⟨μ, hκ, hμ, hF⟩ := IsAccessibleFunctor.exists_isRegular_gt (F.hom ≫ L) κ
    have := SSet.HasCardinalFilteredColimits.of_le C.obj hκ.le
    exact ⟨μ, hμ, (adj.preservesCardinalFilteredColimits_comp_reflector_iff L μ).mp hF⟩
  · intro h
    have := adj.leftAdjoint_preservesCardinalFilteredColimits κ
    have := SSet.PreservesCardinalFilteredColimits.isAccessibleFunctor F.hom κ
    infer_instance

/-- Descent of small colimit preservation along a reflector. -/
theorem preservesColimitsOfSize_comp_reflector_iff {C D : QCat.{max w u}} {F : C ⟶ D}
    {G : D ⟶ C} (adj : Bicategory.Adjunction F G) [SSet.IsFullyFaithful G.hom]
    {E : SSet.{max w u}} [E.Quasicategory] (L : D.obj ⟶ E)
    [SSet.HasColimitsOfSize.{w, u} C.obj] :
    SSet.PreservesColimitsOfSize.{w, u} (F.hom ≫ L) ↔ SSet.PreservesColimitsOfSize.{w, u} L := by
  constructor
  · intro h
    refine ⟨fun K p q hq c hc ↦ ?_⟩
    rw [Category.id_comp] at hq
    subst q
    obtain ⟨d, hd⟩ := SSet.HasColimitsOfSize.exists_isColimit (p ≫ G.hom)
    exact adj.isColimit_map_of_comp_reflector L hc hd (h.isColimit_map (Category.id_comp _) hd)
  · intro h
    have := adj.leftAdjoint_preservesColimits.{w, u}
    infer_instance

end CategoryTheory.Bicategory.Adjunction
