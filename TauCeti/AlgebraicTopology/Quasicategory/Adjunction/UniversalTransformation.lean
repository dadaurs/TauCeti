/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CoCartesianTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes

/-!
# Colimits and universal arrows

Let `L ⊣ R` be an adjunction of quasicategories. A natural transformation `c ⟶ R ∘ g` whose
components are universal arrows has a transpose `L ∘ c ⟶ g` that is an equivalence. In particular
`L` sends a cocone `c` to a colimit cocone if `g` is one. If `L` sends `c` to a colimit cocone, then
`c` is compared with a colimit of its diagram by an edge that `L` sends to an equivalence.

## Main results

* `CategoryTheory.Bicategory.Adjunction.exists_isIso_of_isUniversalArrow`
* `CategoryTheory.Bicategory.Adjunction.exists_edge_of_isColimitCocone_comp`
-/

public section

universe u

open CategoryTheory Simplicial

namespace CategoryTheory.Bicategory.Adjunction

open SSet SSet.QCat

variable {C D : QCat.{u}} {L : C ⟶ D} {R : D ⟶ C} (adj : Bicategory.Adjunction L R)

/-- **A universal arrow is a unit, up to an equivalence**: the transpose of a universal arrow is an
isomorphism of the homotopy category. -/
theorem isIso_homEquiv_symm_of_isUniversalArrow {c : C.obj _⦋0⦌} {d : D.obj _⦋0⦌}
    {m : Edge c (R.hom.app _ d)} (hm : IsUniversalArrow R.hom m) :
    IsIso ((adj.mapHomotopyCategory.homEquiv (HomotopyCategory.mk c) (HomotopyCategory.mk d)).symm
      (HomotopyCategory.homMk m)) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro z
  have h := ((adj.mapHomotopyCategory.homEquiv (HomotopyCategory.mk c) z).symm.bijective.comp
    (hm (HomotopyCategory.objEquiv z)))
  refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp h
  exact adj.mapHomotopyCategory.homEquiv_naturality_right_symm (HomotopyCategory.homMk m) φ

/-- A universal arrow is the composite of a unit and the image of an equivalence. -/
theorem exists_isEquivalence_of_isUniversalArrow {c : C.obj _⦋0⦌} {d : D.obj _⦋0⦌}
    {m : Edge c (R.hom.app _ d)} (hm : IsUniversalArrow R.hom m)
    {u : Edge c (R.hom.app _ (L.hom.app _ c))}
    (hu : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = HomotopyCategory.homMk u) :
    ∃ θ : Edge (L.hom.app _ c) d, θ.IsEquivalence ∧ HomotopyCategory.homMk u ≫
      HomotopyCategory.homMk (θ.map R.hom) = HomotopyCategory.homMk m := by
  let φ : HomotopyCategory.mk (L.hom.app _ c) ⟶ HomotopyCategory.mk d :=
    (adj.mapHomotopyCategory.homEquiv (HomotopyCategory.mk c) (HomotopyCategory.mk d)).symm
      (HomotopyCategory.homMk m)
  obtain ⟨θ, hθ⟩ := HomotopyCategory.homMk_surjective φ
  refine ⟨θ, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 ?_, ?_⟩
  · rw [hθ]
    exact adj.isIso_homEquiv_symm_of_isUniversalArrow hm
  · have h := (adj.mapHomotopyCategory.homEquiv (HomotopyCategory.mk c)
      (HomotopyCategory.mk d)).apply_symm_apply (HomotopyCategory.homMk m)
    rw [Adjunction.homEquiv_unit, hu] at h
    exact (congrArg (fun ψ ↦ HomotopyCategory.homMk u ≫ (SSet.mapHomotopyCategory R.hom).map ψ)
      hθ).trans h

include adj in
/-- The transpose of a natural transformation whose components are universal arrows is an
equivalence. -/
theorem exists_homotopy_of_isUniversalArrow {K : SSet.{u}} {c : K ⟶ C.obj} {g : K ⟶ D.obj}
    (H : Homotopy c (g ≫ R.hom)) (h : ∀ x : K _⦋0⦌, IsUniversalArrow R.hom (H.component x)) :
    ∃ J : Homotopy (c ≫ L.hom) g, ∀ x, (J.component x).IsEquivalence := by
  obtain ⟨E, hE⟩ := adj.exists_homotopy_counit
  let H₁ : Homotopy (c ≫ L.hom) (g ≫ R.hom ≫ L.hom) := H.postcomp L.hom
  let H₂ : Homotopy (g ≫ R.hom ≫ L.hom) g := E.precomp g
  obtain ⟨j, hj⟩ := HomotopyCategory.homMk_surjective
    (HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm H₁) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm H₂))
  refine ⟨ihomEdgeEquiv _ _ j, fun x ↦ ?_⟩
  have hc := Homotopy.homMk_component_comp_homMk_component_eq H₁ H₂ (ihomEdgeEquiv _ _ j)
    (hj.symm.trans (congrArg _ (Equiv.symm_apply_apply _ _).symm)) x
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ← hc]
  obtain ⟨e, he, he'⟩ := hE (g.app _ x)
  have he₁ : H₂.component x = e :=
    (Homotopy.component_precomp E g x).trans (Edge.ext ((E.component_edge _).trans he.symm))
  refine (congrArg (fun φ ↦ IsIso φ) ?_).mp (adj.isIso_homEquiv_symm_of_isUniversalArrow (h x))
  refine (Adjunction.homEquiv_counit _ _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
  · exact congrArg HomotopyCategory.homMk (Homotopy.component_postcomp H L.hom x).symm
  · exact he'.trans (congrArg HomotopyCategory.homMk he₁.symm)

include adj in
/-- A left adjoint sends a cocone to a colimit cocone if the cocone has a natural transformation, by
universal arrows, to the image of a colimit cocone under the right adjoint. -/
theorem isColimitCocone_comp_of_isUniversalArrow {K : SSet.{u}} {c : join K Δ[0] ⟶ C.obj}
    {g : join K Δ[0] ⟶ D.obj} (H : Homotopy c (g ≫ R.hom))
    (h : ∀ x : (join K Δ[0]) _⦋0⦌, IsUniversalArrow R.hom (H.component x))
    (hg : IsColimitCocone g) : IsColimitCocone (c ≫ L.hom) := by
  obtain ⟨J, hJ⟩ := adj.exists_homotopy_of_isUniversalArrow H h
  exact (isColimitCocone_iff_of_homotopy J hJ).2 hg

include adj in
/-- **Comparison of a cocone with a colimit cocone.** Let `c` be a cocone that a left adjoint `L`
sends to a colimit cocone, and suppose that its diagram has a colimit `x'`. The comparison
`e : x' ⟶ x` with the cone point of `c` is sent to an equivalence by `L`, and `c` is a colimit
cocone if `e` is an equivalence. -/
theorem exists_edge_of_isColimitCocone_comp {K : SSet.{u}} {c : join K Δ[0] ⟶ C.obj}
    (hc : IsColimitCocone (c ≫ L.hom)) (h : ∃ a, coslice.IsColimit (join.inl _ _ ≫ c) a) :
    ∃ (x' : C.obj _⦋0⦌) (e : Edge x' ((coslice.π (join.inl _ _ ≫ c)).app _
        (coslice.objEquiv.symm ⟨c, rfl⟩))), (e.map L.hom).IsEquivalence ∧
      (∀ k : K _⦋0⦌, ∃ l : Edge ((join.inl _ _ ≫ c).app _ k) x', HomotopyCategory.homMk l ≫
        HomotopyCategory.homMk e = HomotopyCategory.homMk
          (coslice.leg (p := join.inl _ _ ≫ c) (coslice.objEquiv.symm ⟨c, rfl⟩) k)) ∧
      (e.IsEquivalence → IsColimitCocone c) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨e⟩ := ha.nonempty_edge (coslice.objEquiv.symm ⟨c, rfl⟩)
  refine ⟨_, e.map (coslice.π _), ?_, fun k ↦ ⟨coslice.leg a k,
    coslice.homMk_leg_comp_mapHomotopyCategory_map (HomotopyCategory.homMk e) k⟩, fun he ↦ ?_⟩
  · have h₁ := adj.leftAdjoint_isColimit_map ha
    have h₂ : coslice.IsColimit ((join.inl _ _ ≫ c) ≫ L.hom)
        ((coslice.map (𝟙 K) L.hom (by simp)).app _ (coslice.objEquiv.symm ⟨c, rfl⟩)) := by
      rw [← isColimitCocone_comp_iff, Equiv.apply_symm_apply]
      exact hc
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((h₁.isColimit_iff_isEquivalence_map_π
      (e.map (coslice.map (𝟙 K) L.hom (by simp)))).1 h₂)
    simp only [Edge.map_edge]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← NatTrans.comp_app, coslice.map_π]
  · have := (ha.isColimit_iff_isEquivalence_map_π e).2 he
    rwa [← isColimitCocone_iff, Equiv.apply_symm_apply] at this

end CategoryTheory.Bicategory.Adjunction
