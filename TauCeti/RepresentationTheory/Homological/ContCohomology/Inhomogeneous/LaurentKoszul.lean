/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ProcyclicDecalage
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.LaurentCohomology

/-!
# Koszul comparison for the divided completed Laurent tower in rank one

Project to integral exponents and evaluate at the coordinate generator.
This gives a quasi-isomorphism to the Koszul complex of the zero operator
on the p-completed Laurent ring.
-/

public noncomputable section

namespace TopRep

open CategoryTheory Multiplicative TauCeti

variable {p : ℕ} [Fact p.Prime] (ι : Type) [Fintype ι] [Unique ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R] [T2Space R]
  {ξ : R} (hξ : IsPrimitiveRoot ξ p)

local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (ι → ℤ))
local notation "s₁" => ofAdd (fun _ : ι ↦ (1 : ℤ_[p]))

omit [Unique ι] [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R]
  [T2Space R] [Fintype ι] [IsTopologicalRing R] in
private theorem generator_integral (a : R) :
    generatorOperator (integralLaurent ι hR) s₁ = a • (0 : Module.End R A) := by
  rw [smul_zero]
  ext x
  exact sub_eq_zero.mpr (integralLaurent_action ι hR _ x)

/-- Projection to integral powers followed by evaluation at the coordinate generator. -/
def laurentTowerKoszulMap :
    laurentTowerDecalage ι hR hζ hc hξ ⟶ oneOperatorKoszul (0 : Module.End R A) :=
  continuousDecalageMap (continuous_laurentTower ι hR hζ hc)
      (continuous_integralLaurent ι hR) (laurentTower_regular ι hR hζ hc hξ)
      (integralLaurent_regular ι hR hξ) (laurentTowerProjection ι hR hζ hc) ≫
    dividedGeneratorMap (continuous_integralLaurent ι hR) (integralLaurent_regular ι hR hξ)
      s₁ 0 (generator_integral ι hR _)

theorem quasiIso_laurentTowerKoszulMap : QuasiIso (laurentTowerKoszulMap ι hR hζ hc hξ) := by
  have : IsAdicComplete P A :=
    Ideal.isAdicComplete_extendedIdealCompletion P (Submodule.fg_span_singleton _)
  have : T2Space (integralLaurent ι hR).V := Ideal.t2Space_adicModuleTopology (M := A) P
  have : IsAdicComplete P (integralLaurent ι hR).V := inferInstanceAs (IsAdicComplete P A)
  let E : ℤ_[p] ≃ₜ Multiplicative (ι → ℤ_[p]) :=
    (Homeomorph.funUnique ι ℤ_[p]).symm.trans
      { toEquiv := ofAdd, continuous_toFun := continuous_ofAdd,
        continuous_invFun := continuous_toAdd }
  have hproj := (quasiIso_laurentTower ι hR hζ hc hξ).2
  have heval : QuasiIso (dividedGeneratorMap (continuous_integralLaurent ι hR)
      (integralLaurent_regular ι hR hξ) s₁ 0 (generator_integral ι hR _)) :=
    quasiIso_dividedGeneratorMap _ _ _ (I := P) rfl (Submodule.fg_span_singleton _)
      (Ideal.subset_span (Set.mem_singleton _)) E (fun _ _ ↦ rfl) _
  unfold laurentTowerKoszulMap
  exact quasiIso_comp _ _ (hφ := hproj) (hφ' := heval)

end TopRep
