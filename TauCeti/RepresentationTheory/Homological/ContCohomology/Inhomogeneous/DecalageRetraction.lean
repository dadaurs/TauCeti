/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegerMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.SplitWeights
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# Retractions up to torsion on continuous cohomology

A pair of coefficient maps inverse on continuous cohomology after scaling by a
regular element gives inverse maps on the cohomology of principal décalage.
This does not require any splitting into individual weights after completion.
-/

public section

namespace TopRep

open CategoryTheory HomologicalComplex CochainComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {A B : TopRep.{max v w} k G} {a : k}
  (hA : Continuous fun q : G × A.V ↦ A.ρ q.1 q.2)
  (hB : Continuous fun q : G × B.V ↦ B.ρ q.1 q.2)
  (ha : IsSMulRegular A.V a) (hb : IsSMulRegular B.V a)
  (f : A ⟶ B) (g : B ⟶ A)

local notation "H" => continuousCohomologyFunctor k G
local notation "F" => continuousCochainsIntMap (ContinuousMonoidHom.id G) f hA hB
local notation "J" => continuousCochainsIntMap (ContinuousMonoidHom.id G) g hB hA

theorem continuousDecalageMap_retract
    (h : ∀ n, a • (H n).map (f ≫ g) = a • 𝟙 (continuousCohomology n A)) (i : ℤ) :
    homologyMap (continuousDecalageMap hA hB ha hb f) i ≫
      homologyMap (continuousDecalageMap hB hA hb ha g) i = 𝟙 _ := by
  have he (x : (continuousCochainsInt A hA).homology i) :
      a • homologyMap (J) i (homologyMap (F) i x) = a • x := by
    by_cases hi : i < 0
    · exact (ModuleCat.isZero_iff_subsingleton.mp
        (isZero_continuousCochainsInt_homology A hA hi)).elim _ _
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    let e := continuousCochainsIntHomologyIso A hA n
    have hn := h n
    rw [Functor.map_comp, continuousCohomologyFunctor_map,
      continuousCohomologyFunctor_map] at hn
    have hm := continuousCochainsIntHomologyIso_hom_naturality (ContinuousMonoidHom.id G)
      f hA hB n
    have hl := continuousCochainsIntHomologyIso_hom_naturality (ContinuousMonoidHom.id G)
      g hB hA n
    have heq : homologyMap (F) (n : ℤ) ≫ homologyMap (J) (n : ℤ) ≫ e.hom =
        e.hom ≫ (forget₂ (TopModuleCat k) (ModuleCat k)).map
          (ContinuousCohomology.resMap (ContinuousMonoidHom.id G) f n ≫
            ContinuousCohomology.resMap (ContinuousMonoidHom.id G) g n) := by
      unfold e
      rw [hl, ← Category.assoc, hm, Category.assoc, Functor.map_comp]
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    rw [map_smul, map_smul]
    change a • (homologyMap (F) (n : ℤ) ≫ homologyMap (J) (n : ℤ) ≫ e.hom) x = _
    rw [heq]
    exact congrArg (fun l : continuousCohomology n A ⟶ continuousCohomology n A ↦
      l.hom (e.hom x)) hn
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (continuousCochainsInt A hA).homologyToPrincipalDecalage_surjective
    (regular_continuousCochains_extend hA ha) i x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    continuousDecalageMap]
  rw [← homologyMap_comp_homologyToPrincipalDecalage_apply,
    ← homologyMap_comp_homologyToPrincipalDecalage_apply, ← sub_eq_zero, ← map_sub,
    homologyToPrincipalDecalage_apply_eq_zero_iff, smul_sub, he, sub_self]

theorem quasiIso_continuousDecalageMap_of_scaled_inverse
    (h : ∀ n, a • (H n).map (f ≫ g) = a • 𝟙 (continuousCohomology n A))
    (h' : ∀ n, a • (H n).map (g ≫ f) = a • 𝟙 (continuousCohomology n B)) :
    QuasiIso (continuousDecalageMap hA hB ha hb f) ∧
      QuasiIso (continuousDecalageMap hB hA hb ha g) := by
  have h₁ := continuousDecalageMap_retract hA hB ha hb f g h
  have h₂ := continuousDecalageMap_retract hB hA hb ha g f h'
  exact ⟨⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ⟨_, h₁ n, h₂ n⟩⟩,
    ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ⟨_, h₂ n, h₁ n⟩⟩⟩

end TopRep
