/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Monoidal.ObjectProperty

/-!
# Tensor products and the pseudofunctors of modules on schemes

Pullback of modules along a morphism of schemes is strong symmetric monoidal, and the canonical
isomorphisms `(f ≫ g)^* ≅ f^* g^*` respect the tensor products. In the language of descent theory,
the pseudofunctor `modulesPseudofunctor` of modules on schemes is monoidal
(`Pseudofunctor.IsMonoidal`), with symmetric monoidal categories as values and braided functors as
pullbacks. Quasi-coherent modules contain the structure sheaf and are stable under tensor products,
so the same holds for `qcohPseudofunctor`.

By `TauCeti.CategoryTheory.Sites.Descent.Monoidal.Basic`, descent data of modules therefore have
tensor products.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.isMonoidal_modulesPseudofunctor` and
  `TauCeti.AlgebraicGeometry.Descent.isMonoidal_qcohPseudofunctor`: the two pseudofunctors are
  monoidal.
* `TauCeti.AlgebraicGeometry.Descent.μ_qcohPseudofunctor_map_hom` and its companions for `ε`, `η`
  and `δ`: the comparisons for quasi-coherent modules are those of pullback of modules.

## References

* The Stacks Project, *Sheaves of Modules*, Tag 01CD (pullback of tensor products).
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry.Descent

universe u

noncomputable section

/-! ### All modules -/

/-- The tensor product of modules on a scheme, on the values of `modulesPseudofunctor`. -/
instance monoidalCategoryModulesPseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    MonoidalCategory (modulesPseudofunctor.obj T) :=
  Scheme.Modules.instMonoidalCategory T.as.unop

/-- The symmetry of the tensor product of modules, on the values of `modulesPseudofunctor`. -/
instance symmetricCategoryModulesPseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    SymmetricCategory (modulesPseudofunctor.obj T) :=
  Scheme.Modules.instSymmetricCategory T.as.unop

/-- The functors of `modulesPseudofunctor` are braided, with the comparisons of pullback of
modules. -/
instance braidedModulesPseudofunctorMap {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (modulesPseudofunctor.map f).toFunctor.Braided :=
  Scheme.Modules.pullbackBraided f.as.unop

/-- The pseudofunctor of modules on schemes is monoidal: the isomorphisms `(f ≫ g)^* ≅ f^* g^*`
respect tensor products. -/
instance isMonoidal_modulesPseudofunctor : modulesPseudofunctor.{u}.IsMonoidal where
  isMonoidal_mapComp_hom f g := by
    rw [modulesPseudofunctor_mapComp_hom_toNatTrans]
    have h : NatTrans.IsMonoidal (Scheme.Modules.pullbackComp g.as.unop f.as.unop).inv :=
      inferInstance
    exact h

/-! ### Quasi-coherent modules -/

/-- The structure sheaf is quasi-coherent, and so is a tensor product of quasi-coherent modules. -/
instance isMonoidal_isQuasicoherent_prop (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (isQuasicoherent.prop T).IsMonoidal :=
  Scheme.Modules.isMonoidal_isQuasicoherent T.as.unop

/-- The tensor product of quasi-coherent modules, on the values of `qcohPseudofunctor`. -/
instance monoidalCategoryQcohPseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    MonoidalCategory (qcohPseudofunctor.obj T) :=
  inferInstanceAs (MonoidalCategory (isQuasicoherent.fullsubcategory.obj T))

/-- The symmetry of the tensor product of quasi-coherent modules, on the values of
`qcohPseudofunctor`. -/
instance symmetricCategoryQcohPseudofunctorObj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    SymmetricCategory (qcohPseudofunctor.obj T) :=
  inferInstanceAs (SymmetricCategory (isQuasicoherent.fullsubcategory.obj T))

/-- The functors of `qcohPseudofunctor` are braided, with the comparisons of pullback of modules. -/
instance braidedQcohPseudofunctorMap {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    (qcohPseudofunctor.map f).toFunctor.Braided :=
  inferInstanceAs (isQuasicoherent.fullsubcategory.map f).toFunctor.Braided

/-- The pseudofunctor of quasi-coherent modules on schemes is monoidal. -/
instance isMonoidal_qcohPseudofunctor : qcohPseudofunctor.{u}.IsMonoidal :=
  inferInstanceAs isQuasicoherent.fullsubcategory.IsMonoidal

section Comparison

variable {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T')

/-- The unit comparison of `qcohPseudofunctor.map f` is that of pullback of modules. -/
@[simp]
lemma ε_qcohPseudofunctor_map_hom :
    (ε (qcohPseudofunctor.map f).toFunctor).hom = ε (Scheme.Modules.pullback f.as.unop) :=
  isQuasicoherent.ε_fullsubcategory_map_hom f

/-- The inverse unit comparison of `qcohPseudofunctor.map f` is that of pullback of modules. -/
@[simp]
lemma η_qcohPseudofunctor_map_hom :
    (η (qcohPseudofunctor.map f).toFunctor).hom = η (Scheme.Modules.pullback f.as.unop) :=
  isQuasicoherent.η_fullsubcategory_map_hom f

/-- The tensor comparison of `qcohPseudofunctor.map f` is that of pullback of modules. -/
@[simp]
lemma μ_qcohPseudofunctor_map_hom (M N : qcohPseudofunctor.obj T) :
    (μ (qcohPseudofunctor.map f).toFunctor M N).hom =
      μ (Scheme.Modules.pullback f.as.unop) M.obj N.obj :=
  isQuasicoherent.μ_fullsubcategory_map_hom f M N

/-- The inverse tensor comparison of `qcohPseudofunctor.map f` is that of pullback of modules. -/
@[simp]
lemma δ_qcohPseudofunctor_map_hom (M N : qcohPseudofunctor.obj T) :
    (δ (qcohPseudofunctor.map f).toFunctor M N).hom =
      δ (Scheme.Modules.pullback f.as.unop) M.obj N.obj :=
  isQuasicoherent.δ_fullsubcategory_map_hom f M N

end Comparison

end

end TauCeti.AlgebraicGeometry.Descent
