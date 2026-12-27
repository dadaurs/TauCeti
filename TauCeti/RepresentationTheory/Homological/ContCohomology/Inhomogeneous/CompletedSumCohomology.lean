/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.CompletedSum
import TauCeti.Algebra.Homology.ModuleCat.ControlledPrimitive

/-!
# Continuous cohomology of completed sums

For a compact group, coordinate projections detect continuous cohomology classes of
a completed sum of torsion-free adic coefficients when the power torsion in the
coordinate cohomology is uniformly bounded. This includes both alternatives of
Česnavičius–Koshikawa, Lemma 3.6.
-/

public section

namespace TopRep.IsAdicSum

open CategoryTheory HomologicalComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {J : Type*} {X : TopRep.{max v w} k G} {Y : J → TopRep.{max v w} k G}
  [∀ j, T2Space (Y j).V] {p : k} {π : ∀ j, X ⟶ Y j}
  (h : IsAdicSum p π) (hr : ∀ j, IsSMulRegular (Y j).V p)
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hY : ∀ j, Continuous fun q : G × (Y j).V ↦ (Y j).ρ q.1 q.2)

include h hr hX hY

/-- Coordinate detection on continuous cohomology under a uniform power torsion bound. -/
theorem injective (i e : ℕ)
    (ht : ∀ j, ∀ z : continuousCohomology i (Y j), ∀ n : ℕ,
      p ^ n • z = 0 → p ^ e • z = 0) :
    Function.Injective (fun x : continuousCohomology i X ↦ fun j ↦
      ((continuousCohomologyFunctor k G i).map (π j)).hom x) := by
  let K := continuousInhomogeneousCochains X hX
  let L := fun j ↦ continuousInhomogeneousCochains (Y j) (hY j)
  let φ : ∀ j, K ⟶ L j := fun j ↦
    continuousInhomogeneousCochainsMap X (Y j) (.id G) (π j) hX (hY j)
  have hφ (j : J) (n : ℕ) (f : C(Fin n → G, X.V)) (q : Fin n → G) :
      (φ j).f n f q = (π j).hom (f q) :=
    continuousInhomogeneousCochainsMap_f_apply (.id G) (π j) hX (hY j) n f q
  let a := continuousInhomogeneousCochainsHomologyIso X hX i
  let b := fun j ↦ continuousInhomogeneousCochainsHomologyIso (Y j) (hY j) i
  have hinj : Function.Injective (fun z : K.homology i ↦ fun j ↦ homologyMap (φ j) i z) := by
    refine homologyMap_jointly_injective_of_decay K L φ p e i ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y hxy
      exact ContinuousMap.ext fun q ↦ h.ext _ _ fun j ↦
        (hφ j i x q).symm.trans ((DFunLike.congr_fun (hxy j) q).trans (hφ j i y q))
    · intro x n
      exact (h.decay_maps hr (Q := Fin i → G) x n).mono fun j ⟨g, hg⟩ ↦
        ⟨g, ContinuousMap.ext fun q ↦ (hg q).trans (hφ j i x q).symm⟩
    · intro f hf
      obtain ⟨g, hg⟩ := h.lift_maps (Q := Fin ((ComplexShape.up ℕ).prev i) → G) f hf
      exact ⟨g, fun j ↦ ContinuousMap.ext fun q ↦ (hφ j _ g q).trans (hg j q)⟩
    · intro j z hz
      exact ContinuousMap.ext fun q ↦ (hr j).right_eq_zero_of_smul (DFunLike.congr_fun hz q)
    · exact fun j ↦ h.separated_maps (Q := Fin i → G) j
    · intro j z n hz
      apply (ModuleCat.mono_iff_injective (b j).hom).mp inferInstance
      rw [map_smul, map_zero]
      exact ht j _ n (by rw [← map_smul, hz, map_zero])
  intro x y hxy
  obtain ⟨x', rfl⟩ := (ModuleCat.epi_iff_surjective a.hom).mp inferInstance x
  obtain ⟨y', rfl⟩ := (ModuleCat.epi_iff_surjective a.hom).mp inferInstance y
  apply congrArg a.hom
  apply hinj
  funext j
  apply (ModuleCat.mono_iff_injective (b j).hom).mp inferInstance
  have hj := congrFun hxy j
  have hn := continuousInhomogeneousCochainsHomologyIso_hom_naturality
    (.id G) (π j) hX (hY j) i
  rw [← continuousCohomologyFunctor_map] at hn
  change homologyMap (φ j) i ≫ (b j).hom = a.hom ≫ _ at hn
  change (b j).hom (homologyMap (φ j) i x') = (b j).hom (homologyMap (φ j) i y')
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, hn]
  exact hj

/-- Injectivity in the torsion-free case. -/
theorem injective_of_regular (i : ℕ) (ht : ∀ j, IsSMulRegular (continuousCohomology i (Y j)) p) :
    Function.Injective (fun x : continuousCohomology i X ↦ fun j ↦
      ((continuousCohomologyFunctor k G i).map (π j)).hom x) :=
  h.injective hr hX hY i 0 fun j z n hz ↦ by
    rw [((ht j).pow n).right_eq_zero_of_smul hz, smul_zero]

/-- Torsion-freeness passes to the continuous cohomology of the completed sum. -/
theorem regular (i : ℕ) (ht : ∀ j, IsSMulRegular (continuousCohomology i (Y j)) p) :
    IsSMulRegular (continuousCohomology i X) p := by
  intro x y hxy
  apply h.injective_of_regular hr hX hY i ht
  funext j
  apply ht j
  change p • _ = p • _
  rw [← map_smul, ← map_smul]
  exact congrArg _ hxy

/-- Injectivity when the same power kills every coordinate group. -/
theorem injective_of_annihilated (i e : ℕ)
    (ht : ∀ j, ∀ z : continuousCohomology i (Y j), p ^ e • z = 0) :
    Function.Injective (fun x : continuousCohomology i X ↦ fun j ↦
      ((continuousCohomologyFunctor k G i).map (π j)).hom x) :=
  h.injective hr hX hY i e fun j z _ _ ↦ ht j z

/-- The same power kills continuous cohomology of the completed sum. -/
theorem annihilated (i e : ℕ)
    (ht : ∀ j, ∀ z : continuousCohomology i (Y j), p ^ e • z = 0)
    (x : continuousCohomology i X) : p ^ e • x = 0 := by
  apply h.injective_of_annihilated hr hX hY i e ht
  funext j
  dsimp only
  rw [map_smul, map_zero]
  exact ht j _

end TopRep.IsAdicSum
