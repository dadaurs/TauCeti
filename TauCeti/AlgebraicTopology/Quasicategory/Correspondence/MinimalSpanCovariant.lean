/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanRestricted

/-!
# The mapping spaces of the covariant functor

The covariant functor on admissible arrows induces weak equivalences
onto the full spaces of correspondences with invertible left leg. We
identify the actual induced map on families with the span comparison
applied to the inclusion of arrows as spans with identity left leg.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

variable {C K : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- The full mapping subspace cut out by a condition on the left leg. -/
noncomputable def leftLegSpace (F : Set (C _⦋1⦌)) (x y : (corr C E) _⦋0⦌) :
    ((corr C E).mappingSpace x y : SSet).Subcomplex :=
  mappingSpace.onEdges x y (fstLeg ⁻¹' F)

lemma twistedArrowProjection_stdSimplex (n : SimplexCategory) :
    twistedArrowIso.inv.app n ≫ twistedArrowProjection.app (stdSimplex.{u}.obj n) =
      lower n := by
  have h := spanAnima.run_projection (yonedaEquiv (𝟙 (stdSimplex.{u}.obj n)))
  unfold spanAnima.run at h
  erw [Equiv.symm_apply_apply, twistedArrow.map_id, Category.comp_id, Category.comp_id] at h
  exact h

variable [Quasicategory C]

lemma toTwistedArrow_covariant (E : Set (C _⦋1⦌)) :
    toTwistedArrow (covariant E) =
      twistedArrowProjection.app (wideSubcategory C E : SSet) ≫ (wideSubcategory C E).ι := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_)
  let z : (wideSubcategory C E : SSet).obj (op (Double.ord m.unop)) := k
  change (yonedaEquiv.symm z.val).app m
    ((lower (Double.ord m.unop)).app m (Double.chain (m := m.unop) (𝟙 (Double.ord m.unop)))) =
    C.map (firstHalf.app m.unop).op z.val
  erw [yonedaEquiv_symm_app]

namespace spanAnima

lemma family_covariant (p : Δ[1] ⊗ K ⟶ (wideSubcategory C E : SSet)) :
    family (p ≫ covariant E) =
      shape.obj ⦋1⦌ ◁ twistedArrowProjection.app K ≫ lower ⦋1⦌ ▷ K ≫
        p ≫ (wideSubcategory C E).ι := by
  unfold family
  rw [toTwistedArrow_precomp, toTwistedArrow_covariant, ← Category.assoc (twistedArrow.map p),
    twistedArrowProjection.naturality, Functor.id_map]
  change twistedArrowIso.inv.app ⦋1⦌ ▷ twistedArrow.obj K ≫
    (twistedArrowProjection.app Δ[1] ⊗ₘ twistedArrowProjection.app K) ≫
    p ≫ (wideSubcategory C E).ι = _
  rw [tensorHom_def_assoc, ← comp_whiskerRight_assoc, twistedArrowProjection_stdSimplex,
    ← whisker_exchange_assoc]
  rfl

variable (hE : IsGeometricSetup C E) (x y : (wideSubcategory C E : SSet) _⦋0⦌)

private lemma homEquiv_covariantEndpoints {a b : C _⦋0⦌} (hx : x.val = a) (hy : y.val = b)
    (g : K ⟶ covariantAnima E x.val y.val) :
    (diagramAnima.homEquiv _ _ _ (g ≫ eqToHom
      (show covariantAnima E x.val y.val = covariantAnima E a b by rw [hx, hy]))).val =
      (diagramAnima.homEquiv _ _ _ g).val := by
  subst a b
  rw [eqToHom_refl, Category.comp_id]

end spanAnima

open spanAnima

variable (hE : IsGeometricSetup C E) (x y : (wideSubcategory C E : SSet) _⦋0⦌)

/-- The covariant map on mapping spaces with its codomain restricted to the
correspondences having invertible left leg. -/
noncomputable def covariantMappingSpace :
    ((wideSubcategory C E : SSet).mappingSpace x y : SSet) ⟶
      leftLegSpace (C.core.obj (op ⦋1⦌)) ((covariant E).app _ x) ((covariant E).app _ y) :=
  (covariantInclusion x y hE ≫
    eqToHom (show covariantAnima E x.val y.val = covariantAnima E
      (obj ((covariant E).app _ x)) (obj ((covariant E).app _ y)) by
        rw [obj_covariant, obj_covariant])) ≫
      restrictedComparison _ _ (fun s ↦ yonedaEquiv (left ≫ s) ∈ C.core.obj (op ⦋1⦌)) hE

include hE in
@[reassoc]
lemma covariantMappingSpace_comp :
    covariantMappingSpace hE x y ≫
      (leftLegSpace (C.core.obj (op ⦋1⦌)) ((covariant E).app _ x) ((covariant E).app _ y)).ι =
        mappingSpace.map x y (covariant E) := by
  apply (spanAnima.homEquiv _ _ hE _).injective
  apply (diagramAnima.homEquiv _ _ _).injective
  apply Subtype.ext
  rw [spanAnima.homEquiv_apply, spanAnima.homEquiv_apply,
    ← Category.id_comp (mappingSpace.map _ _ _),
    mappingSpace.familyEquiv_map, family_covariant]
  let u := eqToHom (show covariantAnima E x.val y.val = covariantAnima E
      (obj ((covariant E).app _ x)) (obj ((covariant E).app _ y)) by
        rw [obj_covariant, obj_covariant])
  unfold covariantMappingSpace
  refine (family_restrictedComparison hE ((covariant E).app _ x) ((covariant E).app _ y)
    (fun s ↦ yonedaEquiv (left ≫ s) ∈ C.core.obj (op ⦋1⦌))
    (covariantInclusion x y hE ≫ u)).trans ?_
  unfold u
  rw [homEquiv_covariantEndpoints x y (obj_covariant x).symm (obj_covariant y).symm,
    ← Category.id_comp (covariantInclusion _ _ _), homEquiv_covariantInclusion]

instance isWeakHomotopyEquivalence_covariantMappingSpace :
    IsWeakHomotopyEquivalence (covariantMappingSpace hE x y) := by
  have := isWeakHomotopyEquivalence_restrictedComparison hE ((covariant E).app _ x)
    ((covariant E).app _ y) (fun s ↦ yonedaEquiv (left ≫ s) ∈ C.core.obj (op ⦋1⦌))
  unfold covariantMappingSpace
  exact @IsWeakHomotopyEquivalence.comp _ _ _ _ _
    (@IsWeakHomotopyEquivalence.comp _ _ _ _ _
      (isWeakHomotopyEquivalence_covariantInclusion hE x y) inferInstance) this

end SSet.corr
