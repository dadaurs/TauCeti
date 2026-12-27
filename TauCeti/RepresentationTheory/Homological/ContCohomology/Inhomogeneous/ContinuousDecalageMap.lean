/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.SplitWeights

/-!
# Functoriality of décalage on continuous cochains

The construction respects composition and identity maps, so a computation in
isomorphic coefficient coordinates gives a quasi-isomorphism for the original
representation.
-/

public section

namespace TopRep

open CategoryTheory ComplexShape HomologicalComplex CochainComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {A B C : TopRep.{max v w} k G} {a : k}
  (hA : Continuous fun q : G × A.V ↦ A.ρ q.1 q.2)
  (hB : Continuous fun q : G × B.V ↦ B.ρ q.1 q.2)
  (hC : Continuous fun q : G × C.V ↦ C.ρ q.1 q.2)
  (ha : IsSMulRegular A.V a) (hb : IsSMulRegular B.V a) (hc : IsSMulRegular C.V a)

/-- The identity acts as the identity after décalage. -/
theorem continuousDecalageMap_id :
    continuousDecalageMap hA hA ha ha (𝟙 A) = 𝟙 _ := by
  unfold continuousDecalageMap
  conv_rhs => rw [← principalDecalageMap_id (regular_continuousCochains_extend hA ha)]
  congr 1
  rw [← extendMap_id]
  congr 1
  ext n c g
  exact continuousInhomogeneousCochainsMap_f_apply (.id G) (𝟙 A) hA hA n c g

/-- The chain map associated to a composite is the composite of chain maps. -/
theorem continuousDecalageMap_comp (u : A ⟶ B) (v : B ⟶ C) :
    continuousDecalageMap hA hC ha hc (u ≫ v) =
      continuousDecalageMap hA hB ha hb u ≫ continuousDecalageMap hB hC hb hc v := by
  unfold continuousDecalageMap
  rw [← principalDecalageMap_comp, ← extendMap_comp]
  congr 2
  ext n c g
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (continuousInhomogeneousCochainsMap_f_apply (.id G) (u ≫ v) hA hC n c g).trans ?_
  refine Eq.trans ?_ (continuousInhomogeneousCochainsMap_f_apply (.id G) v hB hC n _ g).symm
  exact congrArg v.hom (continuousInhomogeneousCochainsMap_f_apply (.id G) u hA hB n c g).symm

/-- An isomorphism on coefficients gives an isomorphism after décalage. -/
theorem isIso_continuousDecalageMap (e : A ≅ B) :
    IsIso (continuousDecalageMap hA hB ha hb e.hom) := by
  refine ⟨continuousDecalageMap hB hA hb ha e.inv, ?_, ?_⟩
  · rw [← continuousDecalageMap_comp, e.hom_inv_id, continuousDecalageMap_id]
  · rw [← continuousDecalageMap_comp, e.inv_hom_id, continuousDecalageMap_id]

/-- Transfer a quasi-isomorphism to an isomorphic target. -/
theorem quasiIso_continuousDecalageMap_comp_iso (u : A ⟶ B) (e : B ≅ C)
    (hu : QuasiIso (continuousDecalageMap hA hB ha hb u)) :
    QuasiIso (continuousDecalageMap hA hC ha hc (u ≫ e.hom)) := by
  have := isIso_continuousDecalageMap hB hC hb hc e
  rw [continuousDecalageMap_comp hA hB hC ha hb hc]
  infer_instance

/-- Transfer a quasi-isomorphism to an isomorphic source. -/
theorem quasiIso_continuousDecalageMap_iso_comp (e : A ≅ B) (u : B ⟶ C)
    (hu : QuasiIso (continuousDecalageMap hB hC hb hc u)) :
    QuasiIso (continuousDecalageMap hA hC ha hc (e.hom ≫ u)) := by
  have := isIso_continuousDecalageMap hA hB ha hb e
  rw [continuousDecalageMap_comp hA hB hC ha hb hc]
  infer_instance

end TopRep
