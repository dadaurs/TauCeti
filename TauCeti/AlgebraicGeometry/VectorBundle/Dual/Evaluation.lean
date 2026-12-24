/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The evaluation of a vector bundle on its dual

Let `E` be a finite locally free sheaf on a scheme `X`, with dual `𝓗om(E, 𝒪_X)`. The exact pairing
`FiniteLocallyFreeSheaf.exactPairingObjDual E` of `E` with its dual, in this order, has as
evaluation `𝓗om(E, 𝒪_X) ⊗ E ⟶ 𝒪_X` the evaluation of the internal Hom composed with the symmetry of
the tensor product. This file records that formula, and the same pairing in the category of
quasi-coherent sheaves.

A morphism into an internal Hom is determined by its composite with the evaluation. For a morphism
of schemes `f : X ⟶ Y` and any sheaf of modules `M` on `Y`, it follows that the canonical comparison
`f^* 𝓗om(M, 𝒪_Y) ⟶ 𝓗om(f^* M, 𝒪_X)` is the only morphism under which the evaluation of `f^* M`
corresponds to the pullback of the evaluation of `M`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingObjDual_evaluation`: the evaluation
  of the pairing of `E` with its dual.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingToQuasicoherentDual`: the pairing
  of `E` with its dual in the category of quasi-coherent sheaves.
* `AlgebraicGeometry.Scheme.Hom.eq_pullbackInternalDualComparison`: for any sheaf of modules, the
  characterization of the comparison of the pullback of the dual with the dual of the pullback.

## References

* The Stacks Project, Tag 0C6I (base change for sheaf Hom).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- The evaluation `𝓗om(E, 𝒪_X) ⊗ E ⟶ 𝒪_X` of the pairing of a finite locally free sheaf `E` with
its dual is the symmetry of the tensor product followed by the evaluation of the internal Hom. -/
theorem exactPairingObjDual_evaluation (E : FiniteLocallyFreeSheaf X) :
    @ExactPairing.evaluation X.Modules _ _ _ _ (exactPairingObjDual E) =
      (β_ (dual E).obj E.obj).hom ≫ (ihom.ev E.obj).app (𝟙_ X.Modules) := by
  let := exactPairingDualObj E
  rw [exactPairing_swap_evaluation]
  exact congrArg _ exactPairingOfIsIsoDualTensorIhom_evaluation

/-- In the category of quasi-coherent sheaves, a finite locally free sheaf `E` has the right dual
`𝓗om(E, 𝒪_X)`, with the evaluation and coevaluation of the pairing `exactPairingObjDual E` of the
underlying sheaves of modules. -/
abbrev exactPairingToQuasicoherentDual (E : FiniteLocallyFreeSheaf X) :
    ExactPairing ((toQuasicoherent X).obj E) ((toQuasicoherent X).obj (dual E)) :=
  letI : ExactPairing E.obj (dual E).obj := exactPairingObjDual E
  @ObjectProperty.exactPairingFullSubcategory X.Modules _ _ _
    (Scheme.Modules.isMonoidal_isQuasicoherent X) _ _ this

/-- The evaluation of the pairing `exactPairingToQuasicoherentDual E` of quasi-coherent sheaves is,
on underlying sheaves of modules, the symmetry of the tensor product followed by the evaluation of
the internal Hom. -/
theorem exactPairingToQuasicoherentDual_evaluation_hom (E : FiniteLocallyFreeSheaf X) :
    (@ExactPairing.evaluation _ _ _ _ _ (exactPairingToQuasicoherentDual E)).hom =
      (β_ (dual E).obj E.obj).hom ≫ (ihom.ev E.obj).app (𝟙_ X.Modules) := by
  let : ExactPairing E.obj (dual E).obj := exactPairingObjDual E
  exact (@ObjectProperty.exactPairingFullSubcategory_evaluation_hom X.Modules _ _ _
    (Scheme.Modules.isMonoidal_isQuasicoherent X) ((toQuasicoherent X).obj E)
      ((toQuasicoherent X).obj (dual E)) this).trans (exactPairingObjDual_evaluation E)

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- Let `f : X ⟶ Y` be a morphism of schemes and `M` a sheaf of modules on `Y`. A morphism
`φ : f^* 𝓗om(M, 𝒪_Y) ⟶ 𝓗om(f^* M, 𝒪_X)` under which the evaluation of `f^* M` corresponds to the
pullback of the evaluation of `M` is the canonical comparison. -/
theorem eq_pullbackInternalDualComparison (f : X ⟶ Y) (M : Y.Modules)
    (φ : (Scheme.Modules.pullback f).obj ((ihom M).obj (𝟙_ Y.Modules)) ⟶
      (ihom ((Scheme.Modules.pullback f).obj M)).obj (𝟙_ X.Modules))
    (hφ : φ ▷ (Scheme.Modules.pullback f).obj M ≫ (β_ _ _).hom ≫
        (ihom.ev ((Scheme.Modules.pullback f).obj M)).app (𝟙_ X.Modules) =
      μ (Scheme.Modules.pullback f) ((ihom M).obj (𝟙_ Y.Modules)) M ≫
        (Scheme.Modules.pullback f).map ((β_ _ _).hom ≫ (ihom.ev M).app (𝟙_ Y.Modules)) ≫
          η (Scheme.Modules.pullback f)) :
    φ = f.pullbackInternalDualComparison M := by
  have h := f.pullbackInternalDualComparison_evaluation M
  rw [id_tensorHom, ← Scheme.Modules.pullback_η] at h
  -- Compare the evaluations of both morphisms, after the symmetry of the tensor product.
  apply uncurry_injective
  rw [uncurry_eq, uncurry_eq, ← cancel_epi (β_ _ _).hom,
    ← BraidedCategory.braiding_naturality_left_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, hφ, Functor.map_comp, Category.assoc, ← h,
    Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc]

end AlgebraicGeometry.Scheme.Hom
