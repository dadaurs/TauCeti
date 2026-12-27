/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Map
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor

/-!
# Tate's comparison for towers with stabilizing images

Stabilization of discrete coefficient images implies stabilization for
homogeneous cochains by dehomogenization. If the images also stabilize
on the preceding cohomology groups, the projection to the inverse limit
of cohomology groups is bijective. In degree zero the latter hypothesis
is vacuous.
-/

public noncomputable section

namespace TauCeti.ContinuousCohomology

open CategoryTheory Limits Opposite TopRep
open _root_.ContinuousCohomology (homogeneousCochainsFunctor)

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y Z : TopRep.{v} R G}

theorem homogeneousCochains_range_mono [DiscreteTopology X.V]
    (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
    (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)
    (hZ : Continuous fun q : G × Z.V ↦ Z.ρ q.1 q.2)
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : Set.range f.hom ⊆ Set.range g.hom) (n : ℕ) :
    Set.range (((homogeneousCochainsFunctor R G).map f).f n).hom ⊆
      Set.range (((homogeneousCochainsFunctor R G).map g).f n).hom := by
  rw [← cochainsResMap_id_eq, ← cochainsResMap_id_eq]
  rintro _ ⟨x, rfl⟩
  choose s hs using fun a : X.V ↦ show ∃ b, g.hom b = f.hom a from h ⟨a, rfl⟩
  have hc : Continuous s := continuous_of_discreteTopology
  let a := homogeneousCochainsLinearEquiv X hX n x
  let b : C(Fin n → G, Y.V) := ⟨s ∘ a, hc.comp a.continuous⟩
  refine ⟨(homogeneousCochainsLinearEquiv Y hY n).symm b, ?_⟩
  apply (homogeneousCochainsLinearEquiv Z hZ n).injective
  erw [homogeneousCochainsLinearEquiv_cochainsMap (ContinuousMonoidHom.id G) g hY hZ,
    homogeneousCochainsLinearEquiv_cochainsMap (ContinuousMonoidHom.id G) f hX hZ,
    LinearEquiv.apply_symm_apply]
  exact ContinuousMap.ext fun t ↦
    (continuousInhomogeneousCochainsMap_f_apply (ContinuousMonoidHom.id G) g hY hZ n b t).trans
      ((hs (a t)).trans
        (continuousInhomogeneousCochainsMap_f_apply (ContinuousMonoidHom.id G) f hX hZ n a t).symm)

variable (F : ℕᵒᵖ ⥤ TopRep.{v} R G) [∀ j, DiscreteTopology (F.obj j).V]
  (hF : ∀ j, Continuous fun q : G × (F.obj j).V ↦ (F.obj j).ρ q.1 q.2)
  (hm : (F ⋙ forget (TopRep R G)).IsMittagLeffler)

include hF hm in
theorem cochainTower_isMittagLeffler (n : ℕ) : ((cochainTower F).term n).IsMittagLeffler := by
  intro j
  obtain ⟨k, f, hf⟩ := hm j
  exact ⟨k, f, fun l g ↦ homogeneousCochains_range_mono (hF k) (hF l) (hF j)
    (F.map f) (F.map g) (hf g) n⟩

include hF hm in
theorem cohomologyToLim_bijective_of_stabilization (n : ℕ)
    (hh : ∀ i, i + 1 = n → (cohomologyTower F i).IsMittagLeffler) :
    Function.Bijective (cohomologyToLim F n) := by
  have hC (i : ℕ) : Function.Surjective ((cochainTower F).term i).shift :=
    ModuleTower.shift_surjective_of_isMittagLeffler _ (cochainTower_isMittagLeffler F hF hm i)
  have h : ⇑(cohomologyToLim F n) = ⇑(ModuleTower.limEquivOfIso (cochainTowerHomologyIso F n)) ∘
      ⇑((cochainTower F).homologyToLim n) ∘ ⇑(limitCohomologyEquiv F n) := by
    funext x
    apply Subtype.ext
    funext i
    simp only [cohomologyToLim_apply, Function.comp_apply, ModuleTower.limEquivOfIso_apply,
      ModuleTower.coe_limMap_apply, ModuleTower.productMap_apply, cochainTowerHomologyIso_hom_app,
      ComplexTower.coe_homologyToLim_apply]
    exact (limitCohomologyEquiv_homologyMap_limComplexπ F n i x).symm
  rw [h]
  refine (ModuleTower.limEquivOfIso (cochainTowerHomologyIso F n)).bijective.comp
    (((cochainTower F).homologyToLim_bijective_of_subsingleton_limOne hC n ?_).comp
      (limitCohomologyEquiv F n).bijective)
  intro i hi
  exact (ModuleTower.limOneEquivOfIso (cochainTowerHomologyIso F i)).toEquiv.subsingleton_congr.2
    ((cohomologyTower F i).subsingleton_limOne_of_isMittagLeffler (hh i hi))

end TauCeti.ContinuousCohomology
