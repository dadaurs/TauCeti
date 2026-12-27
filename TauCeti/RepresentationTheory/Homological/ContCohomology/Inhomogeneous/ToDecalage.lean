/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DecalageCycles
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ContinuousDecalageMap

/-!
# From continuous cohomology to the cohomology of décalage

Transport the canonical quotient on cohomology through the homogeneous and
inhomogeneous comparisons. This gives a natural surjective linear map from
continuous cohomology with kernel the classes killed by the chosen scalar.
-/

public noncomputable section

namespace TopRep

open CategoryTheory ComplexShape HomologicalComplex CochainComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y : TopRep.{max v w} k G} {a : k}
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : Continuous fun q : G × Y.V ↦ Y.ρ q.1 q.2)
  (hx : IsSMulRegular X.V a) (hy : IsSMulRegular Y.V a)

local notation "K" => continuousInhomogeneousCochains X hX

/-- Comparison for the extension by zero in negative degrees. -/
def extendedContinuousHomologyIso (n : ℕ) :
    ((K).extend embeddingUpNat).homology (n : ℤ) ≅
      (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n X) :=
  (K).extendHomologyIso embeddingUpNat (j := n) rfl ≪≫
    continuousInhomogeneousCochainsHomologyIso X hX n

/-- The quotient map on continuous cohomology attached to décalage. -/
def toDecalage (n : ℕ) :
    continuousCohomology n X →ₗ[k] (continuousDecalage hX hx).homology (n : ℤ) :=
  ((extendedContinuousHomologyIso hX n).inv ≫
    homologyToPrincipalDecalage a (regular_continuousCochains_extend hX hx) n).hom

theorem toDecalage_surjective (n : ℕ) : Function.Surjective (toDecalage hX hx n) :=
  (homologyToPrincipalDecalage_surjective (regular_continuousCochains_extend hX hx)
    (n : ℤ)).comp ((ModuleCat.epi_iff_surjective
      (extendedContinuousHomologyIso hX n).inv).mp inferInstance)

theorem toDecalage_eq_zero_iff (n : ℕ) (x : continuousCohomology n X) :
    toDecalage hX hx n x = 0 ↔ a • x = 0 := by
  let e := extendedContinuousHomologyIso hX n
  change homologyToPrincipalDecalage a (regular_continuousCochains_extend hX hx)
    n (e.inv x) = 0 ↔ _
  rw [homologyToPrincipalDecalage_apply_eq_zero_iff, ← map_smul]
  exact ((ModuleCat.mono_iff_injective e.inv).mp inferInstance).eq_iff'
    (map_zero e.inv.hom)

theorem extendedContinuousHomologyIso_naturality (u : X ⟶ Y) (n : ℕ) :
    homologyMap (extendMap (continuousInhomogeneousCochainsMap X Y (.id G) u hX hY)
      embeddingUpNat) (n : ℤ) ≫ (extendedContinuousHomologyIso hY n).hom =
      (extendedContinuousHomologyIso hX n).hom ≫
        (forget₂ (TopModuleCat k) (ModuleCat k)).map
          ((continuousCohomologyFunctor k G n).map u) := by
  simp only [extendedContinuousHomologyIso, Iso.trans_hom, Category.assoc,
    extendHomologyIso_hom_naturality_assoc]
  rw [continuousInhomogeneousCochainsHomologyIso_hom_naturality (.id G) u hX hY,
    continuousCohomologyFunctor_map]

/-- The map to décalage is natural for coefficient homomorphisms. -/
theorem toDecalage_naturality (u : X ⟶ Y) (n : ℕ) (x : continuousCohomology n X) :
    toDecalage hY hy n ((continuousCohomologyFunctor k G n).map u x) =
      homologyMap (continuousDecalageMap hX hY hx hy u) (n : ℤ) (toDecalage hX hx n x) := by
  let e := extendedContinuousHomologyIso hX n
  let d := extendedContinuousHomologyIso hY n
  let F := (forget₂ (TopModuleCat k) (ModuleCat k)).map
    ((continuousCohomologyFunctor k G n).map u)
  let φ := extendMap (continuousInhomogeneousCochainsMap X Y (.id G) u hX hY) embeddingUpNat
  have he : F ≫ d.inv = e.inv ≫ homologyMap φ (n : ℤ) := by
    rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← cancel_mono d.hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (extendedContinuousHomologyIso_naturality hX hY u n).symm
  have he' := congrArg (fun f ↦ f ≫ homologyToPrincipalDecalage a
    (regular_continuousCochains_extend hY hy) n) he
  simp only [Category.assoc] at he'
  rw [homologyMap_comp_homologyToPrincipalDecalage (regular_continuousCochains_extend hX hx)
    (regular_continuousCochains_extend hY hy) φ] at he'
  exact congrArg (fun f ↦ f.hom x) he'

/-- Compute the quotient map on the class represented by an extended cocycle. -/
theorem toDecalage_extended_cycle (n : ℕ) (x : (continuousDecalage hX hx).cycles (n : ℤ)) :
    toDecalage hX hx n ((extendedContinuousHomologyIso hX n).hom
      (((K).extend embeddingUpNat).homologyπ (n : ℤ)
        ((principalDecalageCyclesIso a (regular_continuousCochains_extend hX hx) n).hom x))) =
      (continuousDecalage hX hx).homologyπ (n : ℤ) x := by
  change ((extendedContinuousHomologyIso hX n).inv ≫
    homologyToPrincipalDecalage a (regular_continuousCochains_extend hX hx) n) _ = _
  rw [ModuleCat.comp_apply, Iso.hom_inv_id_apply, homologyToPrincipalDecalage_homologyπ_apply,
    Iso.hom_inv_id_apply]

theorem extendedContinuousHomologyIso_hom (n : ℕ) :
    (extendedContinuousHomologyIso hX n).hom =
      ((K).extendHomologyIso embeddingUpNat (j := n) (j' := n) rfl).hom ≫
        (continuousInhomogeneousCochainsHomologyIso X hX n).hom :=
  (rfl)

end TopRep
