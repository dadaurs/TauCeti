/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Basic
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

/-!
# Tensor products and the pseudofunctors of vector bundles and line bundles

The structure sheaf of a scheme is finite locally free, and so is the tensor product of two finite
locally free modules. Hence the pseudofunctor `vectPseudofunctor` of finite locally free modules is
a monoidal pseudofunctor (`Pseudofunctor.IsMonoidal`), with symmetric monoidal categories as values
and braided functors as pullbacks, all inherited from `qcohPseudofunctor`. The same holds for the
pseudofunctor `invertiblePseudofunctor` of invertible modules.

Consequently descent data of finite locally free or invertible modules relative to a family of
morphisms have tensor products, and the functor from modules on the base to descent data is
symmetric monoidal (`TauCeti.CategoryTheory.Sites.Descent.Monoidal.DescentData`). Duals are treated
in `TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Monoidal.Dual`.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.isMonoidal_vectPseudofunctor` and
  `TauCeti.AlgebraicGeometry.Descent.isMonoidal_invertiblePseudofunctor`: the two pseudofunctors
  are monoidal.
* `TauCeti.AlgebraicGeometry.Descent.μ_vectPseudofunctor_map_hom`,
  `TauCeti.AlgebraicGeometry.Descent.μ_invertiblePseudofunctor_map_hom` and their companions for
  `ε`, `η` and `δ`: the comparisons are those of pullback of quasi-coherent modules.

## References

* The Stacks Project, *Sheaves of Modules*, Tag 01CD (pullback of tensor products).
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry.Descent

universe u

noncomputable section

/-! ### Finite locally free modules -/

section Vect

/-- The structure sheaf is finite locally free, and so is a tensor product of finite locally free
modules. -/
instance isMonoidal_isFiniteLocallyFree_prop (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (isFiniteLocallyFree.prop T).IsMonoidal where
  prop_unit := (Scheme.Modules.isMonoidal_isFiniteLocallyFree T.as.unop).prop_unit
  prop_tensor M N hM hN :=
    (Scheme.Modules.isMonoidal_isFiniteLocallyFree T.as.unop).prop_tensor M.obj N.obj hM hN

/-- The tensor product of finite locally free modules, on the values of `vectPseudofunctor`. -/
instance monoidalCategoryVectPseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    MonoidalCategory (vectPseudofunctor.obj T) :=
  inferInstanceAs (MonoidalCategory (isFiniteLocallyFree.fullsubcategory.obj T))

/-- The symmetry of the tensor product of finite locally free modules, on the values of
`vectPseudofunctor`. -/
instance symmetricCategoryVectPseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    SymmetricCategory (vectPseudofunctor.obj T) :=
  inferInstanceAs (SymmetricCategory (isFiniteLocallyFree.fullsubcategory.obj T))

/-- The functors of `vectPseudofunctor` are braided, with the comparisons of pullback of
modules. -/
instance braidedVectPseudofunctorMap {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (vectPseudofunctor.map f).toFunctor.Braided :=
  inferInstanceAs (isFiniteLocallyFree.fullsubcategory.map f).toFunctor.Braided

/-- The pseudofunctor of finite locally free modules on schemes is monoidal. -/
instance isMonoidal_vectPseudofunctor : vectPseudofunctor.{u}.IsMonoidal :=
  inferInstanceAs isFiniteLocallyFree.fullsubcategory.IsMonoidal

variable {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T')

/-- The unit comparison of `vectPseudofunctor.map f` is that of `qcohPseudofunctor.map f`. -/
@[simp]
lemma ε_vectPseudofunctor_map_hom :
    (ε (vectPseudofunctor.map f).toFunctor).hom = ε (qcohPseudofunctor.map f).toFunctor :=
  isFiniteLocallyFree.fullsubcategory_map_ε_hom f

/-- The inverse unit comparison of `vectPseudofunctor.map f` is that of
`qcohPseudofunctor.map f`. -/
@[simp]
lemma η_vectPseudofunctor_map_hom :
    (η (vectPseudofunctor.map f).toFunctor).hom = η (qcohPseudofunctor.map f).toFunctor :=
  isFiniteLocallyFree.fullsubcategory_map_η_hom f

/-- The tensor comparison of `vectPseudofunctor.map f` is that of `qcohPseudofunctor.map f`. -/
@[simp]
lemma μ_vectPseudofunctor_map_hom (M N : vectPseudofunctor.obj T) :
    (μ (vectPseudofunctor.map f).toFunctor M N).hom =
      μ (qcohPseudofunctor.map f).toFunctor M.obj N.obj :=
  isFiniteLocallyFree.fullsubcategory_map_μ_hom f M N

/-- The inverse tensor comparison of `vectPseudofunctor.map f` is that of
`qcohPseudofunctor.map f`. -/
@[simp]
lemma δ_vectPseudofunctor_map_hom (M N : vectPseudofunctor.obj T) :
    (δ (vectPseudofunctor.map f).toFunctor M N).hom =
      δ (qcohPseudofunctor.map f).toFunctor M.obj N.obj :=
  isFiniteLocallyFree.fullsubcategory_map_δ_hom f M N

end Vect

/-! ### Invertible modules -/

section Invertible

/-- The structure sheaf is invertible, and so is a tensor product of invertible modules. -/
instance isMonoidal_isInvertible_prop (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (isInvertible.prop T).IsMonoidal where
  prop_unit := (SheafOfModules.isMonoidal_isInvertible T.as.unop).prop_unit
  prop_tensor M N hM hN :=
    (SheafOfModules.isMonoidal_isInvertible T.as.unop).prop_tensor M.obj N.obj hM hN

/-- The tensor product of invertible modules, on the values of `invertiblePseudofunctor`. -/
instance monoidalCategoryInvertiblePseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    MonoidalCategory (invertiblePseudofunctor.obj T) :=
  inferInstanceAs (MonoidalCategory (isInvertible.fullsubcategory.obj T))

/-- The symmetry of the tensor product of invertible modules, on the values of
`invertiblePseudofunctor`. -/
instance symmetricCategoryInvertiblePseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    SymmetricCategory (invertiblePseudofunctor.obj T) :=
  inferInstanceAs (SymmetricCategory (isInvertible.fullsubcategory.obj T))

/-- The functors of `invertiblePseudofunctor` are braided, with the comparisons of pullback of
modules. -/
instance braidedInvertiblePseudofunctorMap {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (invertiblePseudofunctor.map f).toFunctor.Braided :=
  inferInstanceAs (isInvertible.fullsubcategory.map f).toFunctor.Braided

/-- The pseudofunctor of invertible modules on schemes is monoidal. -/
instance isMonoidal_invertiblePseudofunctor : invertiblePseudofunctor.{u}.IsMonoidal :=
  inferInstanceAs isInvertible.fullsubcategory.IsMonoidal

variable {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T')

/-- The unit comparison of `invertiblePseudofunctor.map f` is that of `qcohPseudofunctor.map f`. -/
@[simp]
lemma ε_invertiblePseudofunctor_map_hom :
    (ε (invertiblePseudofunctor.map f).toFunctor).hom = ε (qcohPseudofunctor.map f).toFunctor :=
  isInvertible.fullsubcategory_map_ε_hom f

/-- The inverse unit comparison of `invertiblePseudofunctor.map f` is that of
`qcohPseudofunctor.map f`. -/
@[simp]
lemma η_invertiblePseudofunctor_map_hom :
    (η (invertiblePseudofunctor.map f).toFunctor).hom = η (qcohPseudofunctor.map f).toFunctor :=
  isInvertible.fullsubcategory_map_η_hom f

/-- The tensor comparison of `invertiblePseudofunctor.map f` is that of
`qcohPseudofunctor.map f`. -/
@[simp]
lemma μ_invertiblePseudofunctor_map_hom (M N : invertiblePseudofunctor.obj T) :
    (μ (invertiblePseudofunctor.map f).toFunctor M N).hom =
      μ (qcohPseudofunctor.map f).toFunctor M.obj N.obj :=
  isInvertible.fullsubcategory_map_μ_hom f M N

/-- The inverse tensor comparison of `invertiblePseudofunctor.map f` is that of
`qcohPseudofunctor.map f`. -/
@[simp]
lemma δ_invertiblePseudofunctor_map_hom (M N : invertiblePseudofunctor.obj T) :
    (δ (invertiblePseudofunctor.map f).toFunctor M N).hom =
      δ (qcohPseudofunctor.map f).toFunctor M.obj N.obj :=
  isInvertible.fullsubcategory_map_δ_hom f M N

end Invertible

end

end TauCeti.AlgebraicGeometry.Descent
