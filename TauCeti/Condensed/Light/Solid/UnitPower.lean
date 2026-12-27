/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.UnitPower
public import TauCeti.Condensed.Light.NullSequence.Generators
public import TauCeti.Condensed.Light.Solid.Monoidal
public import TauCeti.Condensed.Light.Solid.Projective

import TauCeti.CategoryTheory.Monoidal.Functor
import TauCeti.Condensed.Light.Solid.Discrete

/-!
# Solid tensor products of countable powers of the coefficients

Let `R` be a quotient of `ℤ`. In light solid `R`-modules the tensor unit is the discrete
coefficient ring, and the product of copies of it indexed by a type `I` is
`unitPower _ I = ∏_I R`. For countable `I` and `J`, possibly finite or empty, the map
`(∏_I R) ⊗ (∏_J R) ⟶ ∏_(I × J) R` induced by the projections is an isomorphism
(`TauCeti.isIso_unitPowerTensor_lightSolid`). This is the underived form of Rodríguez Camargo,
*Notes on Solid Geometry*, [Theorem 3.2.4(13)](https://arxiv.org/abs/2603.03012v1).

The case `I = J = ℕ` follows from the isomorphism `N ⊗ N ≅ N` for the null-sequence module `N`,
because `∏_ℕ R` is the solidification of `N` and solidification is monoidal. The other cases are
retracts of this one.
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory LightCondensed

namespace TauCeti

variable (R : Type u) [CommRing R]

local notation "Solid" => ObjectProperty.FullSubcategory (@IsLightSolid R _)
local notation "ι" => ObjectProperty.ι (@IsLightSolid R _)
local notation "D" => LightCondMod.LocallyConstant.functor R

private noncomputable abbrev adj : (ι).leftAdjoint ⊣ ι :=
  Adjunction.ofIsRightAdjoint ι

/-- The ambient tensor unit is solid, so it agrees with the solid tensor unit. -/
instance isIso_ε_lightSolid_ι : IsIso (Functor.LaxMonoidal.ε ι) := by
  have h : IsLightSolid (𝟙_ (LightCondMod R)) :=
    IsLightSolid.prop_of_iso (lightCondUnitIso R).symm
      (ModuleCat.isLightSolid_locallyConstant (ModuleCat.of R R))
  have : IsIso ((adj R).unit.app (𝟙_ (LightCondMod R))) :=
    (adj R).isIso_unit_app_of_iso (X := ⟨_, h⟩) (Iso.refl _)
  rw [← Adjunction.unit_app_unit_comp_map_η (adj R)]
  infer_instance

private lemma productIso_inv_comp_π (n : ℕ) :
    (PreservesProduct.iso ι fun _ : ℕ ↦ 𝟙_ Solid).inv ≫ (Pi.π (fun _ : ℕ ↦ 𝟙_ Solid) n).hom =
      Pi.π _ n := by
  rw [Iso.inv_comp_eq, PreservesProduct.iso_hom]
  exact (piComparison_comp_π ι _ n).symm

/-- The null sequence of unit vectors in the countable power of the solid tensor unit. -/
noncomputable def nullSeqToUnitPower : nullSeq R ⟶ (unitPower Solid ℕ).obj :=
  Pi.lift (fun n ↦ nullSeqCoord R n ≫ Functor.LaxMonoidal.ε ι) ≫
    (PreservesProduct.iso ι fun _ : ℕ ↦ 𝟙_ Solid).inv

/-- The coordinate `n` of the null sequence of unit vectors is the coordinate `n` of the
null-sequence module. -/
@[reassoc (attr := simp)]
lemma nullSeqToUnitPower_comp_π (n : ℕ) :
    nullSeqToUnitPower R ≫ (Pi.π (fun _ : ℕ ↦ 𝟙_ Solid) n).hom =
      nullSeqCoord R n ≫ Functor.LaxMonoidal.ε ι := by
  rw [nullSeqToUnitPower, assoc, productIso_inv_comp_π, Pi.lift_comp_π]

/-- The countable power of the solid tensor unit is the countable product of discrete copies of
the coefficient ring. -/
noncomputable def lightSolidPiIso : lightSolidPi R ≅ unitPower Solid ℕ :=
  ObjectProperty.isoMk _ (Pi.mapIso (fun _ ↦ (lightCondUnitIso R).symm ≪≫
    asIso (Functor.LaxMonoidal.ε ι)) ≪≫ (PreservesProduct.iso ι fun _ : ℕ ↦ 𝟙_ Solid).symm)

/-- The identification of the two countable products sends unit vectors to unit vectors. -/
@[reassoc (attr := simp)]
lemma nullSeqToPi_comp_lightSolidPiIso_hom_hom :
    nullSeqToPi R ≫ (lightSolidPiIso R).hom.hom = nullSeqToUnitPower R := by
  simp only [lightSolidPiIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom,
    Iso.symm_hom, nullSeqToUnitPower]
  rw [← assoc]
  congr 1
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp [← (Iso.comp_inv_eq _).2 (nullSeqCoord_comp_lightCondUnitIso_hom R n).symm]

variable {R}

/-- The countable power of the unit is the solidification of the null-sequence module. -/
private lemma isIso_homEquiv_symm_nullSeqToUnitPower
    (hR : Function.Surjective (Int.cast : ℤ → R)) :
    IsIso (((adj R).homEquiv _ _).symm (nullSeqToUnitPower R)) := by
  have h : ((adj R).homEquiv _ _).symm (nullSeqToUnitPower R) =
      (lightSolidificationNullSeqIso hR).hom ≫ (lightSolidPiIso R).hom := by
    rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit, Functor.map_comp, ← assoc]
    refine (nullSeqToPi_comp_lightSolidPiIso_hom_hom R).symm.trans ?_
    exact congrArg (· ≫ (lightSolidPiIso R).hom.hom)
      (unit_comp_lightSolidificationNullSeqIso_hom hR).symm
  rw [h]
  infer_instance

/-- The comparison map for the countable power of the unit with itself is an isomorphism. -/
private lemma isIso_unitPowerTensor_nat (hR : Function.Surjective (Int.cast : ℤ → R)) :
    IsIso (unitPowerTensor Solid ℕ ℕ) := by
  have he := isIso_homEquiv_symm_nullSeqToUnitPower hR
  let e' := ((adj R).homEquiv _ _).symm (nullSeqToUnitPower R)
  have he' : (adj R).homEquiv _ _ e' = nullSeqToUnitPower R := Equiv.apply_symm_apply _ _
  -- The reindexing of `∏_ℕ R` along the bijection `Nat.pair`.
  let r : unitPower Solid ℕ ≅ unitPower Solid (ℕ × ℕ) :=
    Pi.whiskerEquiv (f := fun _ : ℕ ↦ 𝟙_ Solid) (g := fun _ : ℕ × ℕ ↦ 𝟙_ Solid)
      Nat.pairEquiv.symm fun _ ↦ Iso.refl _
  have hr (n m : ℕ) : r.hom ≫ Pi.π _ (n, m) = Pi.π (fun _ : ℕ ↦ 𝟙_ Solid) (Nat.pair n m) := by
    simp [r]
  have key : Functor.OplaxMonoidal.δ (ι).leftAdjoint (nullSeq R) (nullSeq R) ≫ (e' ⊗ₘ e') ≫
      unitPowerTensor Solid ℕ ℕ = (ι).leftAdjoint.map (nullSeqTensorIso R).hom ≫ e' ≫ r.hom := by
    refine Pi.hom_ext _ _ fun ⟨n, m⟩ ↦ ((adj R).homEquiv _ _).injective ?_
    simp only [assoc, unitPowerTensor_comp_π, hr, tensorHom_comp_tensorHom_assoc]
    have hπ (k : ℕ) : (adj R).homEquiv _ _ (e' ≫ Pi.π (fun _ : ℕ ↦ 𝟙_ Solid) k) =
        nullSeqCoord R k ≫ Functor.LaxMonoidal.ε ι := by
      rw [Adjunction.homEquiv_naturality_right, he']
      exact nullSeqToUnitPower_comp_π R k
    have hε : (Functor.LaxMonoidal.ε ι ⊗ₘ Functor.LaxMonoidal.ε ι) ≫
        Functor.LaxMonoidal.μ ι _ _ ≫ (ι).map (λ_ (𝟙_ Solid)).hom =
          (λ_ (𝟙_ (LightCondMod R))).hom ≫ Functor.LaxMonoidal.ε ι := by
      rw [tensorHom_def', assoc, ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]
    rw [Adjunction.homEquiv_δ_comp_tensorHom_comp, Adjunction.homEquiv_naturality_left, hπ, hπ, hπ,
      ← tensorHom_comp_tensorHom, assoc, hε, nullSeqTensorIso_hom_comp_nullSeqCoord_assoc]
  have h : unitPowerTensor Solid ℕ ℕ = inv (Functor.OplaxMonoidal.δ (ι).leftAdjoint
      (nullSeq R) (nullSeq R) ≫ (e' ⊗ₘ e')) ≫
        (ι).leftAdjoint.map (nullSeqTensorIso R).hom ≫ e' ≫ r.hom := by
    rw [IsIso.eq_inv_comp, assoc, key]
  rw [h]
  infer_instance

/-- **The solid tensor product of countable powers of the coefficients.** Let `R` be a quotient of
`ℤ` and let `I` and `J` be countable types. The map `(∏_I R) ⊗ (∏_J R) ⟶ ∏_(I × J) R` of light
solid modules induced by the projections is an isomorphism. -/
theorem isIso_unitPowerTensor_lightSolid (hR : Function.Surjective (Int.cast : ℤ → R))
    (I J : Type*) [Countable I] [Countable J] : IsIso (unitPowerTensor Solid I J) := by
  have := isIso_unitPowerTensor_nat hR
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat I
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat J
  exact isIso_unitPowerTensor_of_injective Solid hf hg

end TauCeti
