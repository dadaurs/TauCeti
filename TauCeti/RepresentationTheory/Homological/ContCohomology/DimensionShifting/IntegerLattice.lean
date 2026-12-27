/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.DiscreteSource
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PadicTranslationAcyclic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Primary

/-!
# The dense integer lattice comparison for discrete p-primary coefficients

Restriction from the p-adic lattice to the integer lattice preserves the
acyclicity of coinduced discrete p-primary modules. Dimension shifting
gives the comparison in all degrees (BMS1, Lemma 7.3).
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory Multiplicative TopRep

variable (p : ℕ) [Fact p.Prime] (d : ℕ)

local notation "L" => Multiplicative (Fin d → ℤ)
local notation "V" => Fin d → ℤ_[p]
local notation "Γ" => Multiplicative (Fin d → ℤ_[p])

/-- The dense map from the discrete lattice into its p-adic completion. -/
def toPadic : L →ₜ* Γ where
  toFun x := ofAdd (fun i ↦ (x.toAdd i : ℤ_[p]))
  map_one' := by simp; rfl
  map_mul' x y := by
    apply toAdd.injective
    funext i
    simp
  continuous_toFun := continuous_of_discreteTopology

theorem toPadic_apply (x : Fin d → ℤ) :
    toPadic p d (ofAdd x) = ofAdd (fun i ↦ (x i : ℤ_[p])) := (rfl)

theorem denseRange_toPadic : DenseRange (toPadic p d) := by
  have h : DenseRange (fun x : Fin d → ℤ ↦ fun i ↦ (x i : ℤ_[p])) :=
    DenseRange.piMap (f := fun _ ↦ Int.cast) fun _ ↦ PadicInt.denseRange_intCast
  exact ofAdd.surjective.denseRange.comp
    (h.comp (toAdd.surjective.denseRange) (continuous_of_discreteTopology)) continuous_ofAdd

variable (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Multiplicative (Fin d → ℤ_[p])) M]

/-- The restricted coinduced module, in additive coordinates. -/
def translationEquiv : C(V, M) ≃+ DiscreteCoind Γ ⊥ M where
  toFun f := DiscreteCoind.ofContinuousMap Γ M ⟨f ∘ toAdd, f.continuous.comp continuous_toAdd⟩
  invFun f := ⟨fun x ↦ f (ofAdd x),
    (DiscreteCoind.isLocallyConstant f).continuous.comp continuous_ofAdd⟩
  left_inv f := ContinuousMap.ext fun x ↦ by simp
  right_inv f := DiscreteCoind.ext fun x ↦ by simp
  map_add' f g := DiscreteCoind.ext fun x ↦ by simp

theorem translationEquiv_apply (f : C(V, M)) (x : Γ) :
    translationEquiv p d M f x = f x.toAdd :=
  DiscreteCoind.ofContinuousMap_apply _ _ _ _

theorem translationEquiv_action (g : L) (f : C(V, M)) :
    translationEquiv p d M ((translation p d M).ρ g f) =
      toPadic p d g • translationEquiv p d M f := by
  apply DiscreteCoind.ext
  intro x
  rw [DiscreteCoind.coe_smul, translationEquiv_apply, translationEquiv_apply]
  rfl


theorem subsingleton_restricted_coind (hp : IsAddPGroup p M) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (res (toPadic p d : (L) →* Γ) (ofDiscreteModule ℤ Γ (DiscreteCoind Γ ⊥ M)))) := by
  let e := discreteSourceCohomologyIso
    (res (toPadic p d : (L) →* Γ) (ofDiscreteModule ℤ Γ (DiscreteCoind Γ ⊥ M)))
    (translation p d M)
    (translationEquiv p d M).toIntLinearEquiv (translationEquiv_action p d M)
    (continuous_of_discreteTopology) (n + 1)
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((isZero_translation_succ d (p := p) (M := M) hp n).of_iso e.symm)

variable [ContinuousSMul (Multiplicative (Fin d → ℤ_[p])) M]

theorem quasiIso_toPadic (hp : IsAddPGroup p M) :
    QuasiIso (restrictHomogeneous (toPadic p d) (ofDiscreteModule ℤ Γ M)) :=
  ContCohomology.quasiIso_restrictHomogeneous_of_coind _ (denseRange_toPadic p d)
    (fun A _ _ _ _ _ ↦ subsingleton_restricted_coind p d A) M hp

end TauCeti.IntegerLattice
