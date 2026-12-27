/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.HomogeneousMittagLeffler
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicFinite

/-!
# Continuous cohomology of limits of finite p-primary modules

For a finite rank p-adic lattice both the finite coefficients and
their continuous cohomology have stabilizing images. The canonical
coefficient projections therefore give a linear equivalence in every
degree, without a surjectivity hypothesis on the transition maps.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Limits Opposite TopRep TauCeti.ContinuousCohomology

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]
  (F : ℕᵒᵖ ⥤ TopRep.{0} R (Multiplicative (Fin d → ℤ_[p])))
  [∀ i, DiscreteTopology (F.obj i).V] [∀ i, Finite (F.obj i).V]
  (hF : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (F.obj i).V ↦
    (F.obj i).ρ q.1 q.2) (hp : ∀ i, IsAddPGroup p (F.obj i).V)

include hF hp in
theorem cohomologyToLim_bijective (n : ℕ) : Function.Bijective (cohomologyToLim F n) := by
  refine cohomologyToLim_bijective_of_stabilization F hF ?_ n ?_
  · exact Functor.isMittagLeffler_of_exists_finite_range _ fun j ↦
      ⟨j, 𝟙 j, Set.finite_range (fun x : (F.obj j).V ↦ (F.map (𝟙 j)).hom x)⟩
  · intro i _
    have (j : ℕᵒᵖ) : Finite ((cohomologyTower F i).obj j) :=
      finite_continuousCohomology p d (F.obj j) (hF j) (hp j) i
    have (j : ℕ) : IsArtinian R ((cohomologyTower F i).obj (op j)) := isArtinian_of_finite
    exact (cohomologyTower F i).isMittagLeffler_of_isArtinian

/-- Tate's projection as an equivalence for finite p-primary coefficients. -/
def finiteLimitEquiv (n : ℕ) :
    continuousCohomology n (limit F) ≃ₗ[R] (cohomologyTower F n).lim :=
  LinearEquiv.ofBijective _ (cohomologyToLim_bijective p d F hF hp n)

theorem finiteLimitEquiv_apply (n i : ℕ) (x : continuousCohomology n (limit F)) :
    (finiteLimitEquiv p d F hF hp n x).val i =
      (continuousCohomologyFunctor _ _ n).map (limit.π F (op i)) x :=
  cohomologyToLim_apply F n i x

theorem finiteLimitEquiv_symm_apply (n i : ℕ) (x : (cohomologyTower F n).lim) :
    (continuousCohomologyFunctor _ _ n).map (limit.π F (op i))
        ((finiteLimitEquiv p d F hF hp n).symm x) = x.val i := by
  rw [← finiteLimitEquiv_apply p d F hF hp, LinearEquiv.apply_symm_apply]

variable {F} {E : ℕᵒᵖ ⥤ TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}
  [∀ i, DiscreteTopology (E.obj i).V] [∀ i, Finite (E.obj i).V]
  (hE : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (E.obj i).V ↦
    (E.obj i).ρ q.1 q.2) (he : ∀ i, IsAddPGroup p (E.obj i).V)

theorem finiteLimitEquiv_naturality (f : F ⟶ E) (n : ℕ) :
    (finiteLimitEquiv p d E hE he n).toLinearMap ∘ₗ
        ((continuousCohomologyFunctor _ _ n).map (limMap f)).hom.toLinearMap =
      ModuleTower.limMap (Functor.whiskerRight f
        (continuousCohomologyFunctor _ _ n ⋙ forget₂ (TopModuleCat R) (ModuleCat R))) ∘ₗ
          (finiteLimitEquiv p d F hF hp n).toLinearMap :=
  cohomologyToLim_naturality f n

end TauCeti.IntegerLattice
